# Internal Partitions of 8-Regular Graphs
## Mathematical supplement to the computer-assisted proof

**Author:** Javier Núñez Gallego-Albertos

This supplement gives the structural arguments behind the tables in the article. Its numbering preserves the identifiers of the canonical internal audit A60 so that one can check the inputs to each calculation. We use only the indicated parts of that argument through P40. We then apply the triangle computation H97, separately reviewed in A61, in place of the longer conclusion of A60. Missing section numbers denote unused arguments. The programs and output records named below are supplied in the archived source tree. The reasoning here and the English replay guide suffice to interpret the computations. The companion Lean 4 project proves the full theorem using a separate reduction to seven profiles. AI assistants contributed to the mathematics, formalization, internal checks and writing.

**Theorem.** Every finite simple 8-regular graph on at least 16 vertices admits a partition into two nonempty sets in which every vertex has at least four neighbours in its own set.

Suppose that \(G=(V,E)\), of order \(n\ge16\), is an exception. We may choose one of minimum order. Write \(e(S)\) for the number of edges induced by \(S\), \(d_S(v)\) for the number of neighbours of \(v\) in \(S\), and \(S_i\) for the vertices in \(S\) of degree \(i\) there. Additions and deletions of vertices in sets are denoted by \(+\) and \(-\). A set is \(j\)-degenerate if each nonempty subset has a vertex of degree at most \(j\) in the subset. A core is a nonempty set inducing minimum degree at least four. A 5-core uses threshold five.

Two disjoint cores extend to an internal partition. Anchor them in opposite parts and maximize the number of internal edges. Any unanchored vertex with \(i\le3\) neighbours on its side would gain \(8-2i>0\) internal edges by switching. Anchored vertices already have four such neighbours. Conversely both sides of any internal partition are cores. No balance condition is involved. Hence \(G\) is connected and the exterior \(T=V-S\) of every core \(S\) is 3-degenerate. Deleting vertices gives \(e(T)\le3|T|-6\) for \(|T|\ge3\), whence \(2|T|+12\le e(S,T)\le4|S|\). Thus \(3|S|\ge n+6\), also immediate if \(|T|<3\). Any inclusion-minimal core has minimum degree exactly four and at most \(3|S|-5\) edges, since deleting a vertex of degree four leaves a 3-degenerate set.

### Notation across the reductions

The order and edge count of a maximizer are always specified together. Write \(n=2m+\epsilon\), where \(\epsilon\) records parity. The persistent parameters are the minimum half-cut \(q\) and least core order \(c\) in P3, the frame order \(N=c+1\) and excess \(s=q-c-5\) in P6, and the difference \(g=n+1-2c\) in P11. Beginning at P15, \(h\) denotes the middle deficit and \(k=q-m-6-h\). The population parameter \(D\) depends on the level, as specified where it is used. Letters for vertices, degrees and local sets are reused locally. A low vertex has degree five in the frame being considered. To say a vertex sees another means they are adjacent.

## P1. The induced edge profile

Write \(n=2m+\epsilon\) with \(\epsilon\in\{0,1\}\), \(f(t)=\max_{|X|=t}e(X)\) and \(a_t=f(t)-f(t-1)\). Regularity gives \(f(n-t)=f(t)+4(n-2t)\) and \(a_{n+1-t}=8-a_t\). Adding or deleting a vertex of any maximizer \(X\) of order \(0<t<n\) gives

\[
 d_X(x)\ge a_t\quad(x\in X),\qquad d_X(y)\le a_{t+1}\quad(y\notin X).
\]

If \(a_t\ge4\), then \(X\) is a core and some outside vertex has at least five neighbours in \(X\), forcing \(a_{t+1}\ge5\). Iteration and symmetry give

\[
 a_t\le3\ (t\le m),\qquad a_{m+1}=4\ \text{if }\epsilon=1,\qquad
 a_t\ge5\ (t>m+\epsilon).
\]

Indeed, a violation at \(t\le m\) forces \(a_{n+1-t}\ge5\). For \(t<m\) the complement of any maximizer has minimum degree at least five, so the maximizer is 3-degenerate. At \(t=m\) in odd order the complement has minimum degree at least four. In even order both parts maximize and at least one contains no core.

## P2. Local inequalities

For \(3\le t\le m\), the deficit \(h(t)=3t-6-f(t)\) is nonnegative and nondecreasing by P1. For \(t=m-\ell\ge3\) with \(\ell\ge1\), fix a maximizer \(X\), write \(H=V-X\) and \(N=|H|\). Then

\[
 2e(H)=6N-D,\qquad D=12+2h(t)-4\ell-2\epsilon.
\]

Counting degrees gives \(|P|=D+|H_7|+2|H_8|\) for \(P=H_5\). Every \(S\subseteq H\) of size at most \(\ell\) satisfies

\[
 e(S)\le\sum_{v\in S}(d_H(v)-5),
\]

since \(e(X\cup S)-e(X)\le3|S|\). If \(D>0\), adding any member of \(P\) to \(X\) gives \(a_{t+1}=3\) and another maximizer. For \(\ell\ge2\) the set \(P\) is independent. For \(\ell\ge3\) each degree-six vertex of \(H\) sees at most one member of \(P\).

## P3. A minimum cut under two degeneracy constraints

Write \(p(X)=4|X|-e(X)\) for half the cut. Minimize it over cuts with both sides 4-degenerate and denote the minimum by \(q\). An inclusion-minimal core and its complement give such a cut, and a feasible cut cannot have an empty side since \(G\) is not 4-degenerate.

At optimum both parts cannot be 3-degenerate. Moving a vertex of own degree at most three lowers \(p\) and adding it to a 3-degenerate set preserves 4-degeneracy. Exactly one side therefore contains a core and, by the same move, that entire side is a core. Among optima minimize the order \(c\) of the core side \(C\). Write \(D=V-C\), \(U=C_4\) and \(Y=D_{\le3}\). Both \(U\) and \(Y\) are nonempty by degeneracy. We call members of \(U\) tight.

1. Every \(u\in U\) is essential, meaning \(C-u\) is 3-degenerate. Indeed \(C-u,D+u\) remains feasible with the same value. Minimality of \(c\) forces \(D+u\) to be the core side, and \(c\le |D|+1\).
2. Thus every \(y\in Y\) has degree three in \(D\) and sees all of \(U\), so \(|U|\le5\) and \(|Y|\le4\). Each \(u\in U\) has a neighbour in \(U\) since \(C-u\) has a vertex of degree at most three. Each neighbour of \(u\) in \(C\) is also essential, since deleting that neighbour makes \(u\) removable.
3. For \(u\in U\), \(y\in Y\), exchanging them gives another optimal core \(C-u+y\) of order \(c\). Both sides are 4-degenerate by step 1. Four edges are lost and four gained, and \(y\) sees every tight vertex. The same rules apply again.

The mass bound excludes \(K_5\). It also excludes \(C=U\), which would give \(|C|\le5\).

## P5. The other extreme and ties

Let \(A,B\) be any optimal cut with core side \(A\), \(P=A_4\), \(Y=B_{\le3}\). For any \(u\in P\) the shift to \(A-u,B+u\) preserves feasibility and value. If \(u\) has a neighbour in \(P\), then \(A-u\) fails to be a core. Thus \(B+u\) is a core and \(A-u\) is 3-degenerate. Every nonisolated vertex of \(G[P]\) therefore sees all of \(Y\), and if \(P\) has an edge every member of \(Y\) has own degree three. When \(|A|=n+1-c\), each degree-four vertex \(z\) of \(B\) meets every edge of \(P\). Otherwise \(A+z\) is a larger optimal core retaining a tight edge, which by the same argument gives an optimal core of order \(c-1\). The order \(n+1-c\) with a tight edge occurs for \(A=D+u\) in P3.

If \(A\) has maximum order among optimal cores, \(P\) is independent. First, \(B\) has no vertex of own degree four, since adding it to \(A\) gives a larger optimal core and preserves feasibility. Suppose \(P\) has an edge. Exchanging either endpoint \(u\) with any \(y\in Y\) gives an optimal core of the same size as in P3. A nonneighbour of \(y\) in \(Y-y\) would have degree four in \(B-y+u\). Thus \(Y\) is a clique and \(|Y|\le2\), as it forms a clique with a tight edge. Since \(\delta(B)=3\), the set \(B-Y\) is nonempty and contains a vertex \(z\) of degree at most three there. Its degree in \(B\) is at least five. Hence \(|Y|=2\), \(d_B(z)=5\) and it sees both members of \(Y\). After exchanging \(u,y\), the vertex \(z\) must see \(u\) to avoid degree four. Applying this to both endpoints of the tight edge gives a \(K_5\) with \(Y\) and \(z\). Consequently the largest optimal core has at least \(n+2-c\) vertices.

In any optimum, for independent \(I\subseteq P\) and each \(J\subseteq I\), the sides \(A-J,B+J\) are 4-degenerate with value \(q\), since the new vertices of \(B+J\) can be removed first at degree four. Exactly one of the following holds.

\[
 \forall v\in A\setminus I,\quad d_J(v)\le d_A(v)-4,
 \qquad
 \forall w\in Y,\quad d_J(w)\ge4-d_B(w).
\]

Each condition says precisely that the corresponding side is a core. The vertices in \(I\) retain own degree four.

## P6. The component of degree five

In P3 additionally minimize \(r=|U|\) over all optimal cores of order \(c\). For \(y\in Y\) take the frame \(H=C+y\), with exterior \(X=V-H\) and order \(N=c+1\). Its minimum degree is five. Let \(L\) be the component of \(y\) in \(G[H_5]\). For \(s=q-c-5\),

\[
 s\ge n+1-2c\ge0,\quad p(H)=q-1,\qquad 2e(H)=6N-6-2s.
\]

Indeed \(q\ge |D|+6\) since \(D\) is 3-degenerate and \(\delta(D)=3\). Counting degrees in \(C\) gives \(r\ge2q-3c\), hence \(5c\ge2n+12-r\).

For each \(v\in L\), following a path from \(y\) by the P3 exchange shows \(H-v\) is an optimal core of order \(c\) whose tight vertices are exactly \(N_L(v)\). Hence \(\delta(L)=r\ge2\) and every edge of \(L\) lies in a triangle there. Deleting adjacent vertices of \(L\), or a vertex \(v\in L\) and any neighbour other than \(v\) of some \(t\in N_L(v)\) in the frame, leaves a 3-degenerate set by essentiality.

Choose \(x\in X\) with \(d_X(x)\le3\). For every \(v\in L\), \(X+v\) has minimum degree three. Hence \(d_H(x)\) equals five or six. In the latter case \(x\) sees all of \(L\). In the former, if \(x\) misses \(v\), it sees all of \(N_L(v)\) by P3 for \(H-v\). Thus \(S=N_H(x)\cap L\) covers every edge of \(L\) and \(R=L-S\) is independent. Each member of \(S\) seeing \(R\) has a neighbour in \(S\) by the triangle property. Hence \(r|R|\le4|S|\). For \(|S|=5\) equality would give all five vertices degree one in \(S\), impossible. Thus \(|L|\le14\).

## P7. The special exchange when \(n=2c-1\)

For any optimal core \(C\) of order \(c\), take \(u\in C_4\) and an exterior vertex \(z\) with \(d_C(z)=4\) missing \(u\). Then \(C-u+z\) is an optimal core of order \(c\). Indeed \(D+u\) also has order \(c\) and is an optimal core by P3. Its tight vertex \(z\) is essential, so the rule follows from P3 on the opposite side. In particular \(N(z)\) covers all edges of \(G[C_4]\).

For a triangle \(K\) in \(L\) and two of its vertices \(u,v\), the set \(X+u+v\) is an optimal core of order \(c\) since \(v\) is tight in \(H-u\). The third vertex \(w\) has degree three in \(H-u-v\). Thus \(X+K\) has minimum degree five by P3. The two sets of minimum degree five cover the graph, intersect precisely in \(K\) and give each triangle vertex three neighbours in either exterior. This requires the equality \(n=2c-1\).

## P8. Counting non-returning walks

In a graph of average degree at least \(d>2\), deleting vertices of degree at most one leaves a nonempty graph of order \(M'\) and average \(D'\ge d\), since each deletion preserves or increases the average. For \(j\ge1\) it contains at least \(M'D'(D'-1)^{j-1}\) oriented walks of length \(j\) without immediate reversals.

Start with a uniform oriented edge and at each step choose uniformly a neighbour other than the preceding vertex. Summation over predecessors shows each oriented edge remains uniform. Writing \(\pi(W)\) for the probability of walk \(W\), concavity of the logarithm bounds the logarithm of the number of walks below by

\[
 \mathbb E\log(1/\pi(W))=\log(M'D')+
 (j-1)\frac{\sum_v d_v\log(d_v-1)}{M'D'}
 \ \ge\ \log(M'D')+(j-1)\log(D'-1),
\]

where \(d_v\) denotes residual degree. The second derivative of \(x\log(x-1)\) is \((x-2)/(x-1)^2\), nonnegative for \(x\ge2\).

## P9. Reducing the degree-five layer

For any P6 frame \(H=C+y\), without minimizing \(r\), put \(P=H_5\). A vertex \(v\in P\) is active when \(H-v\) is 4-degenerate. Equivalently \(H-v\) is an optimal core of order \(c\), since \(X+v\) is 3-degenerate and \(p(H-v)=q\). Activity spreads to the entire component, in particular that of \(y\).

Let \(L\) be an active component and \(\varnothing\ne S\subseteq H-L\) have no edges to \(L\). If \(X\cup S\) is 4-degenerate then

\[
 e(S)<\sum_{v\in S}(d_H(v)-4).
\]

Indeed for \(v\in L\), \(X\cup S\cup\{v\}\) is 4-degenerate and \(v\) has own degree three. The other side lies in \(H-v\). The half-cut is \(q+\sum_S(d_H-4)-e(S)\). A value at most \(q\) would force optimality with the other side a core of order \(c-|S|<c\).

Taking any other cyclic component of \(P\) as \(S\) shows \(X\cup S\) contains a 5-core. Every 5-core of \(H\) must therefore meet \(S\) and contain it entirely since each vertex of \(S\) has just five neighbours in \(H\). This activates the entire component. Conversely each active component has minimum degree two and contains a cycle. Every proper 5-core \(W\) of \(H\) contains \(L\) and its neighbours. Applying the inequality to \(H-W\) gives \(p(W)\ge q\), hence \(3|W|\ge2q\). Removing a tree component of \(P\) leaves a 5-core, since if all 5-cores met that component it would be active. Thus even after peeling to minimum degree five the loss is at most \(\lfloor(N-8-2s)/3\rfloor\).

The union \(L_*\) of the active components has at most 13 vertices. A vertex of degree two in \(X\) sees all of them. One of degree three covers their edges. In the latter case \(S=N(x)\cap L_*\) has at most five vertices and \(R=L_*-S\) is independent. Each vertex of \(S\) sees another in \(S\) by the triangle property. For \(|S|\le4\), use \(2|R|\le4|S|\). For \(|S|=5\) and \(|R|\ge9\), at least 18 edges into \(R\) leave at most seven internal incidences in \(S\). With no isolates, \(S\) induces a three-vertex path and a disjoint edge. Each neighbourhood from \(R\) into \(S\) contains an edge, so the path centre and one endpoint of the disjoint edge see all of \(R\) between them. They have only \(3+4\) neighbours available outside \(S\), a contradiction.

## P10. Orders 16 through 26

The first computation generates the frames forced by P3 and P6 and their possible extensions. We use \(g=n+1-2c\) and the global minimum of \(r=|U|\) over optimal cores of order \(c\). One tree estimate from P12 is valid already. For a tree component \(T\) of the degree-five layer, P9 gives a 5-core disjoint from \(X+T\). The latter set is therefore 3-degenerate. Each vertex of \(T\) has three neighbours in \(X\), so \(e(T)\le3|X|-6-e(X)=s-g\). No small-order exclusion is used here.

### Parameters and frames in active.cpp

For each order the required domain is

\[
 \left\lceil(2n+7)/5\right\rceil\le c\le\lfloor(n+1)/2\rfloor,\quad
 N=c+1,\quad n+1-2c\le s\le\lfloor(N-6)/2\rfloor,\quad q=c+5+s.
\]

The lower bound for \(c\) follows from P6 and \(r\le5\). The upper bound for \(s\) follows from \(2e(H)=6N-6-2s\ge5N\). Enumerate the degree populations satisfying \(n_6+2n_7+3n_8=N-6-2s\), with the remaining \(M\) vertices of degree five. Try all \(3\le l=|L|\le\min(14,M)\). If \(M>l\), each degree-five vertex outside \(L\) must have all five neighbours outside it, requiring \(M-l\ge6-(N-M)\). The root degree in \(L\) runs from \(\max(2,5-(N-M),2q-3c)\) to \(\min(5,l-1)\). The sole additional parameter rejection is \(l>6\) with \((l-5)r\ge20\), excluded at the end of P6.

Number the chosen root \(y\) first, followed by \(L-y\), the remaining degree-five vertices and separate groups for degrees six, seven and eight. Within each group we can arrange the rows in nonincreasing lexicographic order when comparing any two outside their own two positions. Indeed take weights \(w_i=(N+1)^{N-i}\), \(0\le i<N\), and maximize \(\sum_{i,j}w_iw_jA_{ij}\) for the adjacency matrix \(A\) over all such numberings. Exchanging positions \(i<j\) in one group changes the value by

\[
  2(w_i-w_j)\sum_{a\notin\{i,j\}}w_a(A_{ja}-A_{ia}).
\]

The diagonal vanishes and the term for \(ij\) cancels. Each weight exceeds the sum of all later weights. Thus at the first difference away from the pair the one must be in row \(i\). This is also the argument in OrderRows.lean.

Consequently columns of equal type and identical previous entries have the ones first in the current row. Try every feasible number of ones per consecutive identical block, respecting degrees and separation of \(L\) from the other degree-five vertices. A later column requiring more neighbours than the slots left after the current row must have a one now. This preserves a representative of every required orbit, possibly with repetitions.

The recursion checks degree feasibility, the root, minimum degree \(r\) in \(L\), required triangles and absence of \(K_5\). All incidences of rows through \(i\) are fixed upon closing row \(i\). At completion check connectivity of \(L\) and the deletions giving 3-degeneracy in P6. The kernel routine peels vertices below the threshold and terminates with the greatest subset attaining it, since the first vertex removed from any qualifying subset would still have all its neighbours in that subset.

### States and extensions

* For each recognized \(H\), the block routine identifies the degree-five components. A cyclic component activates an optimal core \(H-v\) of order \(c\) at each vertex \(v\). Check the bound of 13 on their union and the bound on loss after removing a tree component and peeling, both from P9.
* For each known optimal core of order \(c\), the state routine requires minimum degree four, between \(r\) and five tight vertices, none isolated in their layer, and essentiality of each. Each known exterior vertex has at most five neighbours in the core. At five it must see the whole tight layer and yields another frame by P3. At four when \(n=2c-1\), each exchange with a nonadjacent tight vertex yields another state by P7. The code variable odd means this exact equality. Close under the reachable states, undoing only those added on the branch.
* Tests on initial subsets apply P1 and the edge bound from degeneracy of the exterior of a core. A 4-degenerate core with 3-degenerate complement must have \(p\ge q\), and order at least \(c\) at equality. If both parameters are equal, P3 applies.
* The remaining vertices form a 3-degenerate subset of \(X\). Choose one of minimum remaining degree, breaking ties by greatest bit mask of previous neighbours. The label test compares each addition with earlier choices using only indices then available. Exact ties allow both choices.
* If \(b\) vertices with \(e\) edges remain, then \(2e=8b-\sum_{v\text{ placed}}(8-d(v))\). For the number \(k\) of previous neighbours of the next vertex use \(k\ge5\), \(k\ge9-b\), \(k\ge8-\lfloor2e/b\rfloor\) by degeneracy, simplicity and minimality of remaining degree. The remaining \(e-8+k\) edges must obey the simple and 3-degenerate bounds for \(b-1\) vertices. Previously placed vertices of deficit \(b\) must see this vertex and those of deficit zero must miss it. Try every legal choice. At the first step enforce the P6 cover.
* A list of risks gives optional rejections. If \(T\) has minimum degree three and the new vertex sees each degree-three vertex there and at least four vertices there in total, the augmented set is a core. When at least three vertices remain outside, this requires \(e(T)+k\le5(|T|+1)-n-6\) for \(k\) incidences into \(T\). Reject at \(k\ge5|T|-n-e(T)\). Omitting risks only weakens the test. Also reject completion of a five-clique.
* At a leaf verify all degrees and test nonconstant binary assignments fixing one vertex in the second colour. Any survivor would need independent validation.

Two additional tests in the version with digest beginning 91ef853205 use the following facts.

1. When the rows of \(L\) are complete, all incidences into \(L\) are known. By P6, \(H-L\) is 3-degenerate, hence has a vertex of degree at most three if nonempty. For \(N-l\ge3\), \(3N-3-s-5l+e(L)\le3(N-l)-6\), giving \(e(L)\le2l-3+s\).
2. On certain prefixes the large-prefix routine repeats the small-set tests for subsets of size at least \(c\) containing the last vertex. All internal edges of those subsets are known, so P1, P3 and the mass bound remain necessary in every completion. No inference is made on untested subsets.

### Elimination order in search02.cpp

The second generator covers orders 25 and 26 with the following changes.

1. Keep the low-row order through \(M\). A tree component of the low layer has size at most \(1+s-g\) by the estimate at the start of P10. If \(s=g\), every nonisolated low vertex has at least \(r\) neighbours in the layer and each edge lies in a triangle. At row \(M\) the requirements for all active components can be checked. Removing one leaves a 3-degenerate set, hence if nonempty it needs a high vertex of residual degree at most three, since other low components lose no neighbours. Use the entire active union for the first exterior cover. These tests follow from P9 without knowing the remaining high rows.
2. Fix a root triangle \(K\). With its rows and all low rows complete, fill the rest by eliminating vertices of \(H-K\), which is 3-degenerate with \(3(N-3)-6-s\) edges. Each residual degree is the prescribed degree minus the known neighbours among deleted vertices. Delete a minimum-degree vertex. Its residual degree is at most three. For current remainder \(R\) the shortfalls from \(\min(3,|R|-1)\) sum to \(s\) at termination, so reject any prefix exceeding this sum. When a high vertex is deleted, try all possible remaining incidences, forcing those with no spare capacity. Undetermined high vertices of equal degree and identical known neighbours can be permuted. Keep an initial segment in each such group and drop the earlier lexicographic order between high rows. When no high vertices remain, carry out the full frame tests. Split work by prefixes at depth \(\min(M-1,N-7)\), which does not depend on the assigned worker.
3. The core routine visits all visible cores. For a violation of \(e(T)\le3t-6\) at \(t\ge5\), deleting a vertex of degree at most three preserves the violation until a core is reached, since such a violation is impossible at order four. The other small-set tests need only cores. Any proper subcore omits a first nonmandatory vertex. It is contained in the greatest core after that omission and retains all earlier vertices, made mandatory on this branch. This proves coverage by induction. Supplemental checks on selected prefixes may skip small sets. They are used only for necessary rejections.

### Replaying the two regions

Use a working copy of the archived source tree, following the English replay guide for the build environment.

~~~sh
python3 pruebas/region.py 16 24 4 > datos/region16_24b.log
python3 pruebas/audit_region.py 16 24 datos/region16_24b.log reg_91ef8532_16_a_24_
python3 pruebas/fast_region.py 25 26 4 > datos/range25_26.log
python3 pruebas/audit_fast.py 25 26 datos/range25_26.log
~~~

For each split all workers traverse the same ordered list up to the split. Assigning the prefix number modulo the worker count partitions that list. Check the classes from the parameter inequalities, all residue classes for every job, the output files and counts. Require the completion record. An interruption does not close a class.

| Orders | Classes | Jobs | Frames | First extensions passing the cover | Survivors |
|---|---:|---:|---:|---:|---:|
| 16–24 | 30 | 54 | 3,195,609 | 427,254,524 | 0 |
| 25–26 | 12 | 42 | 79,958,682 | 702,500,947 | 0 |

The original and regenerated transcripts agree subject to the timing and line-ending convention of the replay guide. The proof from now on may assume \(n\ge27\).

## P11. Crossing two elimination orders

Take a triangle \(K\) from P6 and write

\[
 A=H\setminus K,\quad B=X,\quad |A|=a=c-2,\quad |B|=b=a+g,\quad
 g=n+1-2c,\qquad q=a+7+s,\quad s\ge g.
\]

Each triangle vertex has three neighbours in each wing. For \(z\in K\) with \(\{u,v\}=K-z\), the cuts

\[
 (A+u+v,B+z),\qquad (A+z,B+u+v)
\]

are optimal with the core on the first and second side respectively by P3. Thus \(A,B\) are 3-degenerate and \(p(B)=q-1\).

### Adjusting the second wing

Transfer from \(B\) towards \(A\) any vertex of degree at most four in the union of \(K\) and the current remainder of \(B\), and repeat until none exists. Denote the moved set by \(S\) and write \(R=B-S\), \(H'=K+R\), \(X'=A+S\). Each transfer has exactly four neighbours in the union, all outside \(K\), since the remainder with any pair of \(K\) forms a core before transfer. Both types of cut above retain value and 4-degeneracy. For the second type the receiving side still has \(z\) of degree three. For the first type the receiving side remains a core. This proves the invariant. Each moved vertex has four neighbours in \(A\) together with earlier transfers and four in \(R\) together with later transfers. At termination \(H'\) has minimum degree five, \(|S|\le g\) by minimality of \(c\) and \(p(H')=q-1\).

### Excess in the adjusted low layer

In \(H'_5\) call a vertex active if deleting it leaves a 4-degenerate set. All three vertices of \(K\) are active by the preceding cuts. Activity is constant on components, since any 5-core meeting a component contains it. Every inactive component \(F\) satisfies \(e(F)\le |F|\). Otherwise \(X'+F\) is 4-degenerate as it is disjoint from a 5-core in \(H'-F\). For \(v\in K\), the set \(X'+F+v\) is still 4-degenerate since \(v\) has degree three there, its complement lies in \(H'-v\), and its value is \(q+|F|-e(F)<q\).

Choose \(x\in X'\) of own degree \(d\le3\) by 3-degeneracy. Each induced cycle of the active part contains at least \(5-d\) neighbours of \(x\). Indeed omitting any one vertex \(w\) leaves a path \(J\). Peeling endpoints first makes \(X'+J\) 4-degenerate, with value \(q-1+|J|-e(J)=q\). Its complement lies in \(H'-v\) for \(v\in J\) and contains \(w\) of degree three. Hence \(X'+J\) is a core, so \(x\) has at least \(4-d\) neighbours on the cycle even after any one omission. Applying this to \(K\) gives \(d=2\) or \(3\).

Of at most \(8-d\) active neighbours of \(x\), delete up to four including two in \(K\), leaving at most \(4-d\). The remaining active part is a forest. Thus any subset of \(H'_5\) has edge excess over order at most 14. Indeed deleting \(k\le4\) vertices from the active part loses at most \(5k-1\) edges, giving excess at most \(4k-2\) if a vertex remains. Otherwise use simplicity. Each cyclic active component maximizes excess on the entire component since adjoining connected vertices never decreases excess, and the remaining components have nonpositive excess. In \(H\) the bound is 13 by P9. If the exterior vertex sees the active union, its size is at most six. Otherwise a cover of at most five without isolates allows at most 22 edges. Apply degree at most five for orders up to nine and the edge count from ten on.

### Width of prefixes

Fix elimination orders of \(A\) and \(B\) with at most three later neighbours each. For a prefix \(P\) of length \(i\) in \(A\) put

\[
 D_P=\sum_{v\in P}(3-d_{\rm later}(v)),\qquad \lambda_P=\sum_{v\in P}(6-d_{K+A}(v)).
\]

Use analogous notation for a prefix \(Q\) of length \(j\) in \(B\) relative to \(K+B\), and for the order induced in \(R\) relative to \(K+R\). Later neighbours exclude \(K\). Counting earlier neighbours and those in \(K\), then subtracting twice the internal edges from the degree sum, gives

\[
 e(K+P)=3+3i-\lambda_P+D_P,\qquad
 e(K+P,A-P)=9+\lambda_P-2D_P,
\]

with analogous identities in \(B\).

If \(l\) of these \(i\) vertices have degree five in \(H\), they require \(2l+D_{P,5}\) incidences into earlier vertices or \(K\), with \(D_{P,5}\) their share of \(D_P\). At most \(l+13\) come from \(K\) or other low vertices, by applying the excess bound to the \(l\) vertices and \(K\) and subtracting the triangle. At most \(3(i-l)-(D_P-D_{P,5})\) come from earlier higher vertices. As \(\lambda_P\le l\),

\[
 4\lambda_P\le3i+13-D_P.
\]

For a prefix in \(R\) the corresponding constant is 14.

To transfer this estimate to \(B\) put \(Q_0=Q\cap R\), \(Q_1=Q\cap S\), \(d=|Q_1|\). Then

\[
 D_{Q_0}^{R}\ge D_Q+d,\qquad e(K+Q)\ge e(K+Q_0)+d.
\]

Indeed the sum of degrees in \(B\) over \(Q_1\) is at least \(4d+e(Q_1)\) by the transfer order. The sum of their later degrees in the elimination order of \(B\) is \(3d-D_{Q,1}\), with \(D_{Q,1}\) their contribution to \(D_Q\). Removing the \(e(Q_1)\) internal edges from the count of earlier neighbours leaves at least \(d+D_{Q,1}\) edges from earlier vertices of \(Q_0\) to \(Q_1\). These give the increase in deficit in \(R\) and the second inequality as well. The internal edge identities for \(Q,Q_0\) now give

\[
 \lambda_Q \le 2d+\lambda^{R}_{Q_0}+D_Q-D^{R}_{Q_0}
 \le \frac{3j+14-D_Q}{4}.
\]

In particular, for \(t=i+j\),

\[
 e(K+P,A-P)+e(Q,B-Q)
 =9+e(K,Q)+\lambda_P+\lambda_Q-2D_P-2D_Q
 \le 18+(3t+27)/4. \tag{5}
\]

### Locating the crossing

There exist prefixes such that

\[
 Z=K+P+Q\ \text{is 3-degenerate},\quad
 W=K+P+(B-Q)\ \text{and its complement are 4-degenerate}.
\]

The complement of \(Z\) is also 4-degenerate. For each \(j\) let \(u(j)\) be the least \(i\) such that \(Z\) contains a core and \(v(j)\) the analogous index for \(W\). They exist since \(H\) is a core. The first is nonincreasing and the second nondecreasing. As \(K+B\) contains a core, \(u(0)>v(0)=0\) and \(v(b)>u(b)=0\).

If \(u(j)=v(j)\), the common value is positive. At \(i=0\) both cores would need at least two vertices of \(K\), since \(B\) is 3-degenerate and each triangle vertex sees only three in \(B\). A common triangle vertex would need two neighbours in each of \(Q,B-Q\), impossible. Take \(i\) one below the common value. Then \(Z,W\) are 3-degenerate and their complements become 3-degenerate after removing the next vertex of \(A\). Adding any one vertex to a 3-degenerate set leaves it 4-degenerate.

Otherwise choose \(j\) with \(u(j)>v(j)\) and \(u(j+1)<v(j+1)\). Take
\[
 i=\min\{u(j),v(j+1)\}-1 .
\]
Both thresholds in this minimum are positive. Denote by \(a'\) and \(b'\) the next vertices in the respective orders on \(A\) and \(B\). Then \(Z\) and \(W-b'\) are 3-degenerate. If \(u(j)\le v(j+1)\), adding \(a'\) to \(Z\) creates a core. Otherwise \(u(j+1)<v(j+1)=i+1\), so adding \(b'\) to \(Z\) creates a core. Thus the complement of \(Z\) becomes 3-degenerate upon one deletion. If \(i\ge v(j)\), then \(W\) contains a core, and its complement is 3-degenerate. If \(i<v(j)\), the minimum cannot be \(u(j)>v(j)\). Consequently \(i+1=v(j+1)=v(j)\) by monotonicity. Now \(W\) is 3-degenerate and \(W+a'\) contains a core, so the complement of \(W\) is again 4-degenerate. This argument allows either threshold to stay constant across a step.

At either crossing

\[
 p(Z)\ge\max(q,9+t),\qquad p(W)\ge q.
\]

Summing the half-cuts edge by edge yields

\[
 p(Z)+p(W)=p(B)+e(K+P,A-P)+e(Q,B-Q).
\]

Each edge between \(B\) and \(H\) is cut once, and internal edges crossing their respective prefixes are cut twice. Equation (5) with \(p(B)=q-1\) gives

\[
 \max(q,9+t)+1\le 18+(3t+27)/4 .
\]

Thus \(t\le59\) and \(q\le68\). Using \(q=a+7+s\) and \(s\ge g\) gives \(a+s\le61\) and

\[
 \boxed{n=2a+3+g\le125-g-2(s-g)\le125}.
\]

## P12. Tree contributions and a sharper bound on the order

The estimate \(e(T)\le s-g\) for a tree component of the low layer of a minimum frame was established in P10 for all orders. Throughout the present refinement assume \(n>93\). The mass bound makes every set of size at most fourteen 3-degenerate.

### Low-layer edges

In a minimum frame \(H\) the union \(F\) of active components has at most 21 edges and excess at most ten. If an exterior vertex \(x\) of own degree at most three sees all of \(F\), use the size bound of six. Otherwise \(S_0=N(x)\cap F\) covers the edges, has size \(k\le5\) and has no isolates. For \(z=|F|\),

\[
 e(F)\le 5k-e(S_0),\qquad 2e(F)\le5z,\qquad
 e(F)\le3z-3-k
\]

by degrees and 3-degeneracy of \(F+x\). When \(k\le4\) we have \(e(F)\le18\), sufficient by separating \(z\le7\) and \(z\ge8\). For \(k=5\) and \(e(S_0)=3\), each leaf of the three-vertex path in the cover has its neighbours outside the cover adjacent to the centre as well, by triangles. The centre has only three places, so at least two incidences are lost from \(5k-e(S_0)\). For \(e(S_0)\ge4\) the bound is 21.

At \(k=5\) this proves the excess bound for \(z\le9\) or \(z\ge11\). At \(z=10\) it remains to exclude \(e(F)=21\). This requires four cover edges and all five cover vertices saturated at degree five. No leaf can be adjacent to a vertex of cover degree at least two by the centre argument. Thus the cover is a triangle and a disjoint edge. The endpoints of the edge share four outside neighbours in \(F\). Each triangle vertex has three outside neighbours. Of the five vertices outside the cover at least three see the triangle, and each that does sees at least two of it. Among the four seeing the edge, at least two also see the triangle. Take all seeing both together with \(S_0\) and \(x\). This gives a core since each triangle vertex retains at least two of its three outside neighbours upon dropping the only possible vertex missing the edge. This contradicts the mass bound. Excess at most ten persists in every subset of \(F\), by connectedness and the cycle in each active component.

In a minimum frame each low tree component \(T\) has \(e(T)\le\rho=3|X|-6-e(X)\) and order at most \(\rho+1\) by P10. In the adjusted frame \(H'=K+R\) put \(u=|S|\), \(r'=g-u\). Its exterior \(X'\) has deficit \(\rho'=s-u\) since \(p(X')=q-1\). An inactive component \(T\) also satisfies \(e(T)\le\rho'\) since \(X'+T\) is disjoint from a 5-core. It can be unicyclic only for \(\rho'\ge3\), by P11 and simplicity.

In the active part of \(H'_5\) remove up to five neighbours of the vertex \(x\) in P11, including two in \(K\), leaving at most \(3-d\) active neighbours. The rest is a forest. Each component \(J\) of this forest has size at most \(r'+1\). Indeed \(X'+J\) is 4-degenerate by leaf deletion, has value \(q\) and contains \(x\) of degree at most three. Its complement lies in \(H'-v\) for \(v\in J\), hence is an optimal core of size at least \(c\). Now \(|H'|=c+1+r'\) gives the assertion.

### Prefix bounds

Let \(E(l,r,\rho)\) bound the edges on \(K\) and \(l\) further low vertices of one wing. Here \(r\) denotes frame order minus \(c+1\), independent of the tie parameter of P6. At \(r=0\) use the minimum-frame bound, also valid for \(H'\) of this size by the optimal cut in P11. With \(z\) active vertices among these \(l+3\) and \(M=l+3-z\), maximize over \(3\le z\le l+3\).

\[
 \begin{aligned}
 E(l,0,\rho)&=\max_z\left[\min(21,z+10,\lfloor5z/2\rfloor)+\lfloor M\rho/(1+\rho)\rfloor\right],\\
 E(l,r,\rho)&=\max_z\left[\min(z+14,\lfloor5z/2\rfloor,24+\lfloor (z-5)_+ r/(1+r)\rfloor)
 +\begin{cases}\lfloor M\rho/(1+\rho)\rfloor&\rho<3,\\ M&\rho\ge3\end{cases}\right]\quad(r>0).
 \end{aligned}
\]

The third entry in the second minimum counts edges removed with up to five neighbours and the remaining forest. Removing \(k\) of them loses at most \(5k-1\) edges since two are adjacent. The expression \(5k-1+(z-k)r/(1+r)\) increases with \(k\). The other forest bounds follow from the ratio at most \(h/(1+h)\) of edges to vertices for components of order at most \(h+1\).

At the crossing of P11 write \(l,h\) for the numbers of low and higher vertices in \(P\), and \(k,j\) for the corresponding counts in \(Q_0=Q\cap R\), using degree five in the respective frame as the low degree. Put \(d=|Q\cap S|\). The incidence counts and \(D^R_{Q_0}\ge d\) give

\[
 2l+3\le3h+E(l,0,s-g),\qquad
 2k+3+d\le3j+E(k,g-u,s-u).
\]

The transfer in P11 also gives \(\lambda_P\le l\) and \(\lambda_Q\le k+d\), whence

\[
 p(Z)+p(W)\le q+17+l+k+d,\qquad
 p(Z)\ge9+l+h+k+j+d.
\]

In particular \(h+j\le8\). The elementary excess bounds give \(l\le3h+14\), \(k+d\le3j+14\).

Also \(p(W)\ge n-|W|+5\) and \(p(W)\ge |W|+1\). If \(W\) contains a core, its complement is 3-degenerate and deleting one vertex makes \(W\) 3-degenerate. Thus \(e(W)\le3(|W|-1)-6+8\). Otherwise \(W\) is 3-degenerate and adjoining the next vertex \(a'\) of \(A\) creates a core. Such a core must contain \(a'\), so \(a'\) had at most four neighbours in the complement of \(W\), which becomes 3-degenerate on losing it. Thus \(e(V-W)\le3(n-|W|-1)-6+4\). Both sides have order at least five by \(p(W)\ge q\) and the range of \(n\). Thus for \(\Delta=k+j+d-l-h\),

\[
 a\le10+l+k+d-s-\max(0,\Delta-2-s,g-3-s-\Delta).
\]

Suppose \(n=2a+3+g\ge106\). Put \(t=s-g\), \(x=3h+10-l\) and \(r_0=8-h-j\). For every \(z\), \((1+t)\min(21,z+10)\le21+t(z+10)\). Multiplying the first prefix inequality by \(1+t\) and adding \(t(l+3-z)\) to the active contribution gives

\[
  (1+t)(2l+3-3h)\le21+t(l+13),\qquad x(t+2)\ge3h+2.
\]

Hence \(x\ge1\). From the second inequality we need only \(k+d\le3j+14\). The first two terms of the penalty give \(a\le58-3r_0-x-g-t\) and \(a\le24+8h-2x+r_0\). Since \(2a+g\ge103\), eliminating the upper bound on \(g\) gives

\[
  2x+g+2t+6r_0\le13,\qquad 16h\ge42+6x+4r_0+2t.
\]

Thus \(x+t\le6\), whence \(x(t+2)\le x(8-x)\le16\) and \(h\le4\). For \(h\le3\), one needs \(x=1\) and \(t=r_0=0\), forcing both \(h=3\) and \(h=0\). For \(h=4\) we have \(3x+t\le11\), hence \(x\le3\). For \(x=1,2,3\) the joint bounds on \(t\) give \(x(t+2)\le7,12,12\) respectively, whereas at least 14 is required. Consequently \(n\le105\).

The historical arithmetic check is in pruebas/cross_count.py. The function maxlow there is used in later bounds.

## P15. Propagation of the middle deficit

Put \(h=h(m)\) and \(q_0=m+6+h\). Every 3-degenerate set \(T\) of order \(t\ge m\) satisfies

\[
 p(T)\ge t+6+h .
\]

by deleting down to \(m\) vertices, losing at most three edges per step. Apply this to the exterior of \(C\) in P3, which has at least \(m\) vertices, to obtain

\[
 \rho=s-g-h\ge0,\quad k=q-q_0=n-c-m+\rho\ge0.
\]

In fact \(a_m=3\). For a maximizer \(X\) of order \(m-1\) its complement \(H\) has minimum degree five and at least \(8-2\epsilon+2h(m-1)>0\) vertices of degree five by P2. Adding one to \(X\) gives equality and \(h(m-1)=h\). Call this \(X\) exact, and likewise any 3-degenerate set of order \(t\ge m\) with \(p(X)=t+6+h\).

Starting from \(X\) we can reach an exact set of size \(m+k-1\) by adjoining at each step any degree-five vertex in the current complement \(H\). There \(|H|=c+1-\rho\) and \(p(H)=q-1\). For \(\rho>0\) at least one more step is possible.

1. As long as \(H\) has minimum degree five each addition has exactly three neighbours in \(X\), preserving 3-degeneracy and equality. The number of degree-five vertices in \(H\) is at least \(2p(H)-2|H|\), positive initially and increasing by four in this lower bound per addition.
2. If two low vertices \(u,v\) are adjacent, \(X+u+v\) has value \(t+7+h\), one below the 3-degenerate bound at its size. It contains a core and is 4-degenerate by removing \(u,v\) first. Its complement is 3-degenerate. Thus \(t+7+h\ge q\). Before \(t=m+k-1\) the low layer is independent, preserving minimum degree five after each deletion.
3. At \(t=m+k-1\) a low edge \(uv\) would make \(X+u+v\) an entire optimal core. Moreover \(H-u\) is 4-degenerate by removing \(v\) and using 3-degeneracy of \(H-u-v\), and is an optimal core of size \(c-\rho\). Thus \(\rho=0\) and \(H\) is a P6 frame with \(u\) adjoined to \(H-u\). If \(\rho>0\) independence again permits extension.

This holds on every branch. A final low edge forces \(s=g+h\). In its absence we have a large independent low layer.

## P16. The first low edge occurs within one step

By P12, \(n\le105\). Let \(X\) be any maximizer of order \(m-1\) and \(H\) its complement of order \(N=\lceil n/2\rceil+1\le54\). Write \(F=H_5\) and \(p,b,z\) for the populations of degrees five, seven and eight in \(H\). Then

\[
 D=8-2\epsilon+2h\ge6,\qquad p=D+b+2z .
\]

A low edge gives \(k=0\) by P15. Otherwise, for some \(x\in F\), the low layer of \(H-x\) contains an edge.

Suppose that \(F\) and every such layer are independent. Write \(r_w=d_F(w)\). Every degree-six vertex sees at most one member of \(F\), since deleting one of two would retain an edge in the new low layer. Let \(L\) be the set of degree-six vertices seeing \(F\), of size \(l\). Each has a unique parent in \(F\). Deleting any two \(x,y\in F\) leaves minimum degree five by independence after the first deletion, and \(X+x+y\) is exact.

Every low edge after the double deletion lies in a low triangle. Indeed adding its endpoints to the exact set violates the 3-degenerate bound as in P15. Its complement must be 3-degenerate. Without a common low neighbour it would have minimum degree four, impossible since the complement is nonempty in this range.

1. Every degree-seven vertex \(w\) has \(r_w\le6\). Otherwise after deleting two of its seven neighbours in \(F\) it would be low and retain edges to the other five, incapable of forming a triangle since \(F\) is independent.
2. An edge of \(L\) has endpoints with different parents, since the low layer after deleting just one parent is independent. Delete both parents. A third low vertex completing a triangle cannot come from \(F\), as both endpoints lost their sole incidence into \(F\). A vertex of original degree six would share a parent with one endpoint. A degree-eight vertex cannot drop to five in two deletions. Hence each such edge joins neighbours of a degree-seven vertex and

\[
 2e(L)\le\sum_{d_H(w)=7}(7-r_w)(6-r_w).
\]

3. Counting edges out of \(F\), then incidences from \(L\) outside \(F\), gives

\[
 l=5p-\sum_{d_H(w)\ge7}r_w,\qquad
 5l-2e(L)\le6(N-p-l)+(p-D)-(5p-l).
\]

The second bound counts degrees outside \(F\cup L\), subtracting incidences into \(F\). Substitution gives

\[
 \begin{aligned}
 6N &\ge 10(p+l)+D-2e(L)\\
 &\ge 61D+
 \sum_{d_H(w)=7} \big[60-10r_w-(7-r_w)(6-r_w)\big]
 +\sum_{d_H(w)=8} (120-10r_w)\\
 &\ge 61D.
 \end{aligned}
\]

The first bracket is \((6-r_w)(r_w+3)\). This contradicts \(6N\le324<366\le61D\).

Thus a low edge occurs within one addition and \(0\le k\le1\). For \(k=1\) it occurs at the endpoint in P15, forcing \(\rho=0\). For \(k=0\) we already have \(\rho=0\) by \(k=n-c-m+\rho\). Therefore

\[
 \boxed{c=m+\epsilon-k,\quad g=1-\epsilon+2k,\quad s=g+h,\quad k\in\{0,1\}.}
\]

The exterior of any optimal core of order \(c\) is exact. Deleting any of its degree-three vertices leaves an exact maximizer of size \(m-1+k\).

### Applying the count earlier

The incidence proof works starting with a maximizer of order \(t\in\{m-3,m-2\}\) satisfying \(h(t)=h\) if the low layer and all its one-deletion successors are independent. After two deletions the remainder has minimum degree five and the enlarged set is 3-degenerate. Two further additions on an edge violate the density bound since \(t+4\ge m\). Thus \(61D\le6N\) with \(D=12+2h-4(m-t)-2\epsilon\).

We always have \(h(m-2)=h\) by positivity of \(D\) in P2 at that order. For \(k=1\), independence after one deletion starting at \(m-2\) follows since a low edge at any maximizer of order \(m-1\) would give \(k=0\). Thus

\[
 61(4-2\epsilon+2h)\le6(m+\epsilon+2).
\]

This forces \(h\le\epsilon\) and \(n\ge37\) in odd order or \(n\ge78\) in even order.

Starting at \(m-3\), both independence assertions follow from P2. If \(h(m-3)=h\), then \(61(2h-2\epsilon)\le6(m+\epsilon+3)\). Otherwise every maximizer at \(m-3\) has a complement of minimum degree at least six and \(h(m-3)\le\epsilon\). Its average degree is at most \(6+2/(m+\epsilon+3)\), so there is a degree-six vertex and the deficit increases by at most one. Hence \(h\le2+\epsilon\), with equality requiring \(n\ge76-\epsilon\).

### Trees and revised crossing bounds

In a P6 minimum frame every low tree component \(F\) is an isolate. Indeed \(X\) is exact of order \(m-1+k\). If \(|F|\ge2\), P9 gives \(X+F\) 3-degenerate of order at least \(m\), contradicting P15 since \(e(X+F)=3|X+F|-6-h+e(F)\). In the adjusted frame of P11 an inactive component \(F\) has at most \(r=g-u\) edges. Use the same argument with exterior order \(m-1+k-r\) and deficit \(h+r\). If the enlarged set still has order below \(m\), use \(e(F)\le |F|\le r\).

For \(n\ge37\) every set of at most fourteen vertices remains 3-degenerate by mass. In P12 we can use \(E(l,0,0)\) and \(E(k',g-u,g-u)\) for the two low counts \(l,k'\). For \(|Z|\ge m\) apply P15, otherwise \(p(Z)\ge q\). Both give \(p(Z)\ge9+t+h\), with \(t\) the total prefix length. The minimum penalty for \(W\) above \(q\) is \(\max(0,\Delta-2-g,-3-\Delta)\), since each positive term corresponds to a side of order at least \(m\) after at most one deletion, allowing P15. The high counts therefore sum to at most \(8-h\). The revised calculation in pruebas/profile_bound.py gives \(n\le98\), with the surviving table in datos/profile_bound.log. In particular \(h\le2\) for \(k=0\) and \(h\le1\) for \(k=1\).

### Stability at the critical order

Put \(t_0=m-1+k\). Every 3-degenerate maximizer \(X\) at that order has complement \(H\) of minimum degree five. For \(k=0\) this is P2. For \(k=1\) choose \(x\) of own degree at most three. Since \(a_m=3\) its degree is three and \(X-x\) maximizes at \(m-1\). In \(H+x\) the low layer is independent by \(k=1\) and contains \(x\). Thus \(H\) retains minimum degree five.

Any degree-three \(x\) of \(X\) can be exchanged with any nonadjacent low vertex \(v\) in \(H\). The new maximizer remains 3-degenerate because \(v\) sees three in \(X-x\). For all these maximizers \(p(H)=q-1\). Each low edge gives a minimum frame as in P15. Hence the triangle test applies even after exchanges with isolated low vertices.

## P19. Maximum loss before reaching a 5-core

For a minimum frame \(H\) as in P16 with exterior \(X\), \(N=c+1\) and \(s=g+h\), every nonempty \(J\subseteq H\) of minimum degree five satisfies

\[
 N-|J|\le \left\lfloor\frac{N-6-2s}{5}\right\rfloor .
\]

For proper \(J\) its exterior is 3-degenerate of size at least \(m\). By P15, \(3|J|/2\ge p(J)\ge n-|J|+6+h\). Substitute \(n=2N-3+g\). For \(J=H\) use the degree sum.

Deleting an isolated vertex of the low layer maintains minimum degree five and grows the exterior with exactly three contacts. Iterate while possible, at most the indicated number of times. Throughout, the exterior is 3-degenerate with \(p=t+6+h\) at order \(t\). Every edge of the remaining low layer lies in a low triangle. Indeed adding its two endpoints to the exterior raises the half-cut by one, at new order at least \(m\). This violates P15 for a 3-degenerate set, so the remainder is 3-degenerate. Without a common low neighbour it would have minimum degree four.

For \(5\le N-6-2s<10\), deleting any original isolate \(v\) leaves a low layer without isolates. Two original isolates \(v,w\) therefore have two adjacent common degree-six neighbours. In fact \(w\) must lie in a new low triangle, and its neighbours there can only be vertices dropping from degree six on losing \(v\). Each common degree-six neighbour needs another adjacent to it and to both isolates, by applying the same triangle property to its edge with \(w\).

## P20. No deficit jump at the third level

For \(27\le n\le98\) we have \(h(m-3)=h\). Suppose otherwise. Take a maximizer \(U\) at \(m-3\) and put \(J=V-U\). By the P16 argument the minimum degree of \(J\) is six, \(h(m-3)=h-1\), and the degree excess over six is \(2\epsilon-2h(m-3)\le2\). Put \(F=J_6\) and \(Y=J-F\). Thus \(|Y|\le2\) and \(|F|\ge m+\epsilon+1\ge15\).

For \(v\in F\), \(U+v\) maximizes at \(m-2\). Independence of its complementary low layer excludes triangles in \(F\). For every edge \(vw\) in \(F\), \(U+v+w\) maximizes at \(m-1\). If \(v,w\) have no common degree-seven neighbour in \(J\), the new low layer lies in \(F\). Every edge there needs a low triangle by P15, impossible. Hence no four-cycle of \(F\) uses such an edge, since its remaining two vertices would be adjacent lows.

Put \(B=N_J(Y)\cap F\), \(C=F-B\). Then \(C\) is independent. Indeed for an edge \(vw\) of \(C\), no member of \(Y\) can have degree five after deleting \(v,w\), even if we delete one further low vertex. Each low layer would lie in \(F\) and be independent by the triangle property for these exact exteriors. This contradicts P16, which forces an edge in the first layer or some one-step successor.

Each member of \(C\) has six neighbours in \(B\) and \(|B|\le14\). Counting places in \(B\) gives \(6|C|\le5|B|\), whence \(|F|\le25\). For \(v\in C\) its six neighbours have degree at least four in \(F\). Since no triangle or four-cycle of \(F\) goes through \(v\), their neighbours other than \(v\) are disjoint and outside the first neighbourhood. Thus \(|F|\ge1+6+6\cdot3=25\). Equality forces each of the six neighbours to see two vertices of \(Y\). Of the fourteen available incidences into \(F\) at most two remain, giving \(|B|\le8\), impossible. Thus \(C\) is empty, contradicting \(|F|\ge15\).

Consequently \(61(2h-2\epsilon)\le6(m+\epsilon+3)\). Every maximizer at \(m-2\) has minimum degree three. In a 3-degenerate maximizer at \(m-1+k\), the first \(2+k\) steps of every elimination order with at most three later neighbours have degree exactly three.

## P21. No deficit jump at the fourth level

For \(27\le n\le98\) also \(h(m-4)=h\). A jump requires \(h\ge1\) and \(n\le89\) by P16. Take a maximizer \(U\) at \(m-4\) and \(J=V-U\). No vertex of \(J\) can have degree five by P2 and P20. The degree excess above six is

\[
 D=4+2\epsilon-2h(m-4)\le6 .
\]

There are degree-six vertices, so \(h(m-4)=h-1\). Write \(F=J_6\), \(Y=J-F\), \(z=|J_8|\), \(f=|F|=m+\epsilon+4-D+z\) and \(b=e(Y)\). For \(S\subseteq J\), \(1\le |S|\le4\), P20 gives

\[
 e(S)\le \sum_{v\in S}(d_J(v)-5)-1.
\]

Thus \(F\) has no triangle or four-cycle, and no member of \(J_7\) sees three consecutive vertices of a path in \(F\).

Any five- or six-cycle \(C\) in \(F\) is induced. Adjoining it to \(U\) gives a set of order at least \(m\) with one edge more than P15 allows for a 3-degenerate set. Thus all of \(J-C\) must admit elimination at degrees at most three. Outside \(C\), a vertex of \(F\) sees at most one vertex of a pentagon or two of a hexagon, since otherwise there is a triangle or square. The first elimination therefore requires a vertex of \(Y\) seeing at least four cycle vertices if of degree seven, or five if of degree eight. For a pentagon only the latter is possible by the restriction on consecutive triples.

In a graph of girth at least five on at most eight vertices, deleting at most three edges leaves a forest. Consider the unique possible cyclic component. For order \(p\) it has at most \(\lfloor p\sqrt{p-1}/2\rfloor\) edges by counting vertices at distance one and two from an average root. For \(5\le p\le8\) keeping a spanning tree suffices. Thus by applying this to the neighbours in \(F\) of each member of \(J_8\), we can delete at most \(3z\) edges of \(F\) and obtain a graph \(R\) of girth at least six and average degree at least

\[
 d=6-(7D-2b)/f .
\]

Indeed there are \(7D-6z-2b\) edges into \(Y\). For \(d>2\), the Moore lower bounds on order for girth six and seven are respectively

\[
 M_6(d)=2(1+(d-1)+(d-1)^2),\qquad M_7(d)=1+d+d(d-1)+d(d-1)^2 .
\]

To prove them, peel degrees at most one as in P8. For girth seven, all endpoints of non-returning walks of length at most three from a root are distinct. Average over roots and use P8 at each length. For girth six, start two depth-two trees from opposite ends of an edge without reusing it. Girth makes them disjoint and collision-free. Average over edges using the counts for lengths one, two and three divided by the number of unoriented edges.

The arithmetic check in pruebas/jump4.py, using \(27\le n\le89\) and \(h(m-4)\in\{0,1\}\), always gives \(d>2\). The condition \(f\ge M_6(d)\) leaves only \(D=6\) and

\[
 42\le f\le46\qquad\text{or}\qquad
 (f,z,b)\in\{(12,0,0),(12,0,1),(13,0,0),(13,1,0),(14,0,0),(14,1,0),(14,2,0)\}.
\]

**Large \(F\).** Peeling \(R\) to minimum degree two leaves \(42\le p\le46\) vertices since \(d\ge5\) and \(M_6(5)=42\). By P8 there are at least \(80p\) non-returning walks of length three. They join ordered pairs at distance three, at most \(p(p-1-5^2)\le20p\) by counting the first two levels. Two distinct walks between the same pair form a hexagon by girth. If the pair counts are \(r_i\), each hexagon occurs twelve times in \(\sum r_i(r_i-1)\). Cauchy's inequality gives at least \(80p(4-1)/12\ge840\) hexagons.

On the other hand, for each hexagon of \(F\) the first vertex of \(Y\) in the elimination must see \(a,b',d',e\) in a suitable cyclic ordering \(a,b',c,d',e,f'\). At degree seven the two omissions must be opposite. At degree eight any omission can be extended to an opposite pair. For fixed vertex in \(Y\) choose two disjoint edges among its neighbours and one of two pairings of their endpoints by two paths of length two. Each path is unique because \(F\) has no squares. At most ten edges lie among the neighbours by the preceding girth-five count. Thus there are at most \(6\cdot2\binom{10}{2}=540\) hexagons, a contradiction.

**Small \(F\) with \(z>0\).** We have \(b=0\), \(z\le2\). A pentagon requires two degree-eight vertices seeing it entirely. Indeed the first deletion must have this type and after it vertices of \(F\) still have degree at least four and those of \(Y\) lost no neighbour at this step. For \(z=1\) there are no pentagons. For \(z=2\) it suffices to delete up to three edges once in one of the two neighbourhoods. In both cases the remaining girth is at least six and the average at least \(6-36/f\), contradicting \(M_6(6-36/f)>f\).

**Small \(F\) with \(z=0\).** There are no pentagons. If there is a hexagon number it cyclically \(0,\ldots,5\) so some \(y\in Y\) sees \(0,1,3,4\). Adding any three-vertex path of \(F\) to \(U\) gives a maximizer at \(m-1\). Its complementary low layer must triangulate every edge. Low vertices coming from \(F\) are independent, or they close a cycle of length at most five with the path.

Adding \(0,1,2\) leaves \(y\) and 3 adjacent in that layer. The triangle requires a neighbour of \(y\) in \(Y\) seeing 3. It is unique, say \(w\), since \(b\le1\). Adding \(1,2,3\) similarly requires \(w\) to see 0 and 4. In particular \(y,w\) share the adjacent neighbours 3 and 4. Adding only 3 and 4 to \(U\) leaves a maximizer at \(m-2\) with \(y,w\) adjacent low vertices in its complement, forbidden by P2. Without hexagons the girth of \(F\) is at least seven, contradicting \(M_7(6-42/f)>f\).

## P22. Tight forests in the family of optima

For \(g=0\) in every minimum optimal core \(C\) of P3 the set \(U=C_4\) induces a forest without isolates on two to five vertices. Only acyclicity needs proof. Removing the vertices of a cycle of order \(i\le5\) from \(U\) would cost at most \(3i\) edges. But \(e(C)=3|C|-5-h\) since \(c=m+1\) and \(q=q_0\). The remainder has order between \(m-4\) and \(m-2\) and exceeds the maximum of P21 by one edge. Thus each link \(G[N_L(v)]\) of the active layer of P6 is such a forest.

For \(D=V-C\), \(Y=D_3\) and \(Z_u=D_4-N(u)\), shifting to the optimum \(D+u\) yields

\[
 U'=\{u\}\cup Y\cup Z_u,\qquad Y'=N(u)\cap U .
\]

In particular \(Y\) is independent and the transitions \(C\mapsto D+u\) between minimum optima pair by inversion. Summing over all such \(C\) gives

\[
 \sum_C |U||Y|=\sum_C 2e(U),\qquad
 \sum_C\sum_{u\in U}|Z_u|=\sum_C \bigl(|U|(|U|-1)-2e(U)\bigr).
\]

The first identity sums the sizes of \(Y'\). The second uses the sizes of \(U'\) and the first. Neither this inversion at fixed order nor the acyclicity argument is assumed for \(g>0\).

## P23. Three common parents and the exclusion of six

Use the P16 count. The complement \(J\) of an exact exterior of order \(m-3\) or \(m-2\) has minimum degree five. Its low layer \(F\) and all one-deletion successors are independent, where at \(m-2\) the second assertion is used only when \(k=1\). Put \(r_w=d_F(w)\). Each degree-six vertex has at most one neighbour in \(F\).

For every degree-seven vertex \(w\) and any three distinct neighbours \(a,b,d\) in \(F\), a second degree-seven vertex sees \(w\) and all three. Indeed deleting \(a,b\) puts \(wd\) in a low triangle by P16. Its third vertex cannot be in \(F\) or have degree six by the independences, nor can it have degree eight. For \(r_w\ge4\) there is a degree-seven neighbour seeing all the parents of \(w\) at once. Otherwise choose a parent missed by each of the at most three candidates and extend the choice to three, contradicting the preceding property.

It follows that \(r_w\le5\). P16 excluded seven. Six would give adjacent degree-seven vertices \(w,u\) with the same six neighbours \(S\) in \(F\). No other degree-seven vertex can see three of \(S\). Its partner for these three could be neither \(w\) nor \(u\), since both are saturated. Together the two pairs and three parents would form a seven-vertex core, excluded by mass.

Adding \(S,w,u\) to the exterior creates a set containing a core. Members of \(S\) each add three edges to the exterior and \(w,u\) one each, with 13 edges among the eight. This exceeds P15. The remaining set in \(J\) must therefore be 3-degenerate. The first deletion must be a degree-eight vertex \(z\) seeing at least five of \(S\). Degree-five vertices saw none of the removed vertices, degree-six vertices at most one and degree-seven vertices at most two. None of these types can be deleted at the next step either. A second degree-eight vertex seeing at least five of \(S\) shares at least four with \(z\), making an eight-vertex core with \(w,u\) and those four. Seeing only four requires adjacency to \(z\), and at least three common neighbours in \(S\) again give a seven-vertex core with the two pairs. The remainder had at least two vertices at the start since \(n\ge27\). This proves the claimed bound.

### Optimal stars

For an exact exterior \(U\) of order \(m-3+k\) the hypotheses just used hold. For \(w\in J_7\) and any subset \(I\) of at least three parents of \(w\) in \(F\), \(U+w+I\) is the core side of an optimal cut. It is 4-degenerate by removing \(I\), then \(w\), then \(U\). Its half-cut is \(p(U)+3=q\) since \(w\) sees one in \(U\) and each member of \(I\) sees four in \(U+w\). Its order is at least \(m+1+k\), so P15 forces a core and the complement is 3-degenerate. Apply P3. At order \(m-3\) when \(k=1\) the same count excludes any degree-seven vertex with three degree-five neighbours since the cut would be below optimum.

If adjacent degree-seven vertices \(w,u\) share five neighbours \(S\) in \(F\), every \(x\in U_3\) seeing neither must see at least four of \(S\). Indeed the optimal star requires a neighbour in every triple \(I\) of \(S\). Seeing exactly one would make \(x\) tight next to a tight vertex in \(I\). Then \(u\) has exterior degree three and P5 requires \(xu\). Thus each triple meets the neighbourhood of \(x\) in at least two elements.

## P24. A minimum optimum with two tight vertices for \(g=0\)

For \(27\le n\le98\) with \(g=0\), the P6 minimum \(r\) equals two. From any minimum frame whose active layer has no degree-two vertex one reaches a frame with such a vertex by at most two changes of wing across triangles of P7.

Write \(F\) for the active union in \(H_5\) and suppose \(\delta(F)\ge3\). Degrees and triangles here are taken in \(F\). By P22 each vertex neighbourhood induces a forest without isolates. If \(T\subseteq F\) of order \(t\ge2\) contains an edge, then \(H-T\) is 3-degenerate. When at least three vertices remain, substituting \(e(H-T)=e(H)-5t+e(T)\) gives

\[
 e(T)\le2t-3+h
\]

For \(2\le t\le6\) the bound is \(2t-3\) by P21, since \(|H|=m+2\). If only two vertices remain in the first calculation, \(t\ge13\) and \(e(T)\le2t-1\) follows either from P12 where applicable or from a five-vertex cover without isolates giving at most \(25-3=22\) edges. Fewer than two remaining would violate \(|F|\le13\).

Choose \(x\in X_3\) by P16. By P6, \(S=N(x)\cap F\) is a cover without isolates. Put \(z=|F|\), let \(\mu(uv)\) count common neighbours of an edge in \(F\), and put \(\alpha(K)=\sum_{uv\in E(K)}(\mu(uv)-1)\) for each triangle. Maximize over edges and triangles respectively.

| Cover size | \(z\) | \(e(F)\) | Maximum \(\mu\) | Maximum \(\alpha\) | Records |
|---:|---:|---:|---:|---:|---:|
| 5 | 7 | 12 | 2 | 2 | 270 |
| 5 | 8 | 14 | 2 | 2 | 210 |
| 5 | 8 | 15 | 2 | 2 | 300 |
| 5 | 9 | 17 | 2 | 2 | 120 |

To reproduce this table, pruebas/forest_cover.py lists all labelled graphs without isolates on \(S\) of size two through five. Every other vertex supplies a row of three to five neighbours in \(S\) and no further edges. Thus row multisets suffice. Each row must induce a forest without isolates. While adding rows exclude only degrees above five and cycles in neighbourhoods. Test prefixes of all sizes through 13 inclusive, requiring minimum degree three, a triangle on each edge, and the final bounds \(e(F)\le2z-1\), \(e(T)\le2t-3\) for \(2\le t\le6\). No quotient by permutations of \(S\) is taken. See datos/forest_cover.log.

For any triangle \(K\) of \(F\), P7 gives the opposite minimum frame \(X+K\) with \(K\) active, since its three vertices have degree five in the frame and each pair together with \(X\) gives an optimal core of order \(c\). No outside vertex of \(F\) sees all three by P22. Thus \(\alpha(K)\) counts members of \(F-K\) with two neighbours in \(K\).

If two distinct vertices in \(X_3\) miss the same \(v\in F\), choose a triangle through \(v\). They see the other two vertices by the cover property, so both join the active low layer on the opposite side. The edge opposite \(v\) has at least three common neighbours in that layer. By the table that active layer must have minimum degree two.

Otherwise any two members of \(X_3\) together with \(F\) would form a core. Each sees five vertices of \(F\) by the table and every vertex of \(F\) gains at least one neighbour. This core has order \(z+2\) and at least \(e(F)+10\) edges, exceeding \(5(z+2)-n-6\) in each row. Thus \(|X_3|=1\). Choose \(K\) with \(\alpha(K)=2\). In the opposite frame the two neighbours of distinct pairs of \(K\) become two degree-three vertices of the exterior \(H-K\). If the new active layer has minimum degree three the same alternative applies. They cannot have a common omission in \(K\) by \(\max\mu\le2\) in \(F\), but could omit the same vertex of the new layer outside \(K\). In that case the first argument gives a second change of wing. This excludes the global hypothesis \(r\ge3\).

## P25. The price of isolated low vertices in a prefix

Take a minimum frame \(H\) with exterior \(X\) of order \(t_0\). Let \(F\) be the active part of the degree-five layer, of order \(z\) with \(e_F\) edges. All other low vertices are isolated in the layer. Let \(Q\) be a two-vertex prefix in an elimination of \(X\) at degrees at most three. Write \(b\) for the number of neighbours of \(Q\) in \(H-F\). In the elimination order of \(A=H-K\) from P11 consider a prefix with \(j\) high vertices and \(l\) lows, of which \(i\) are isolates. Of the high vertices let \(\eta\) have degree at least seven in \(H\).

Deleting \(Q\) from \(X\) leaves a maximizer at \(m-3+k\) by P20. In \(J=H+Q\) each degree-six vertex has at most one degree-five neighbour by P23. Each isolate in the prefix of \(A\) needs two or more incidences from earlier high vertices since it sees no low vertices, including \(K\). For an isolate missed by \(Q\), a preceding degree-six vertex of \(H\) also missed by \(Q\) cannot supply a second incidence to another missed isolate. An exceptional high vertex supplies at most three by the elimination order. Discounting two incidences per isolate hit by \(Q\) as well gives

\[
 2i\le j+2\eta+2b,\qquad
 l-\eta\le z-3+\lfloor j/2\rfloor+b. \tag{6}
\]

A degree-six vertex of \(H\) seeing two isolates has a degree-six neighbour seeing it and both isolates. This holds regardless of the special numerical range in P19. Delete one isolate and apply the P19 triangle property to the edge between the high vertex and the other isolate. Thus every prefix degree-six vertex with at least two isolated successors there requires an edge to another high vertex. The earlier endpoint of this edge belongs to the prefix and spends one of its three forward slots. At least \((2i-j-2\eta)_+/2\) degree-six vertices are of this type, and an edge serves at most two of them. The P12 count improves to

\[
 2l+3+\left\lceil(2i-j-2\eta)_+/4\right\rceil\le 3j+e_F. \tag{7}
\]

To bound \(\lambda_P\) use \(l-\eta\) in place of \(l\), with \(i-\eta\ge l-\eta+3-z\). The actual prefix length remains \(l+j\).

If \(X_3\) contains at least two vertices we may choose two of them for \(Q\) by P20. Using the largest two cover sizes \(s_1,s_2\) gives \(b\le10-s_1-s_2\). With just one such vertex \(x\), the second step uses a neighbour of \(x\) of original degree four in \(X\). Hence \(b\le9-s_1\). For \(g=0\) this improves to \(9-s_1-\tau\), where \(\tau\) is the minimum size of a set meeting all triangles of \(F\). Indeed the degree-four neighbour must meet every triangle by P7.

### The case \(g=0\)

Every triangle \(K\) of \(F\) gives an opposite frame with the same parameters by P7. The prefix estimates apply to both wings. Put \(j_*=j+\eta\), \(l_*=l-\eta\). These preserve total size and give \(\lambda_P\le l_*\). Do the same on the opposite side. By P16 the two \(j_*\) sum to at most \(8-h\). In (6) and (7) replace \(j\) by \(j_*\) and \(l\) by \(l_*\), drop \(\eta\) and take \(i_*=(l_*-z+3)_+\) in the loss term. This is valid since the new loss term is no larger. When \(l_*<0\), a nonnegative maximum bounds it automatically. By (7) no \(l_*>31\) is needed.

The computation in pruebas/pairlimit.py uses the P24 catalogue extended to allow degree two. Use the following domain and filters only for \(n\ge37\).

* Generate all labelled covers with all possible rows as in P24. The canon routine in pruebas/linkcatalog.py returns a permutation of the input graph using colour refinement, individualization and permutation. A permutation suffices since all distinct results are retained. Representatives need not be unique. The fresh option regenerates the layers. For each subset of \(t\ge2\) active low vertices require at most \(2t-3+h\) edges and at most \(2t-3\) for \(t\le6\), as in P24.
* In pruebas/linkprop.py a state consists of an active layer \(F\) and the multiset of covers \(S_x=N(x)\cap F\) for \(x\in X_3\). There are one to four such \(x\), since each sees at least two of \(K\) and there are nine incidences. They are independent by P20, since deleting two adjacent ones from \(X\) would lose only five edges. No low vertex occurs in more than three covers. If adjoining any subfamily to \(F\) reveals a core of order \(t\) with more than \(5t-37-6\) edges, reject by the mass bound using the actual edge count.
* For a triangle \(K\) form one binary matrix for each \(v\in K\). Its rows are the common neighbours in \(F\) of the other two vertices, apart from \(v\). Its columns are the \(x\) omitting \(v\) in their cover. Entries are adjacencies. The row vertices miss \(v\) by P22. On changing wings, the column vertices become exactly the new row vertices. Indeed each such \(x\) has degree five in \(K+X\) and sees the other two, while each vertex of this type has degree three in \(X\). The reverse argument identifies the new columns. Thus the opposite triple of matrices consists of the transposes up to permutations of rows, columns and triangle indices. This is the test using signature and rev.
* For \(0\le j_*\le8\) each state computes the largest \(L(j_*)\) of the \(l_*\) satisfying both bounds. Let \(R\) be the analogous opposite profile. P16 with \(a=m-1\) requires

\[
 a\le\max_{i+j\le8-h}\left(10+L(i)+R(j)-h-
       \max(0,R(j)+j-L(i)-i-2,L(i)+i-R(j)-j-3)\right).
\]

Both indices are nonnegative. Substitution of upper bounds on the low counts cannot decrease the expression inside the outer maximum. The same relation must hold with the profiles interchanged.
* Discard a state if some triangle has no remaining opposite state satisfying the matrix and profile restrictions. Iterate to stability. Inductively no iteration deletes a realized frame in a counterexample.

The results in datos/pairlimit.log give \(n\le67,63,59\) for \(h=0,1,2\) respectively.

### Exchange within a layer

Take \(x\in X_3\), \(v\in F-S_x\). The P16 exchange gives a new minimum frame. The old neighbours of \(v\) in \(F\) remain low and now see the new low vertex \(x\). Its exterior is \(X'=X-x+v\). Along with \(v\), the other members of \(X_3\) missing \(v\) remain in \(X'_3\). Those seeing \(v\) leave the degree-three layer. Each neighbour of \(x\) of degree four in \(X\) missing \(v\) also enters \(X'_3\).

The incidence relation between \(N_F(v)\) and the low vertices of \(F-v\) missed by \(x\) is preserved after dropping zero rows. The latter vertices touching the first set stay low and active. Conversely any vertex of the new layer missed by \(v\) and touching the first set was already in \(F\), since it lost no edge on removing \(v\). The graph induced by \(N_F(v)\) is unchanged. The number of covers omitting \(v\) equals the new number omitting \(x\) by the description of \(X'_3\).

If \(|X_3|=1\), choose a neighbour \(y\) of \(x\) of degree four in \(X\), available by P20. For each possible exchange vertex \(v\), if no state with at least two covers preserves the above incidences and omission count, then \(y\) must see \(v\). All such \(v\) must therefore fit in a set of at most four vertices of \(F\) meeting every triangle by P7. Apply this filter after each preceding iteration.

For \(u\in X_3-x\) missing \(v\), its new cover has size at most

\[
 5-\left|(S_u\cap S_x)\setminus N_F(v)\right|,
\]

because each of the subtracted neighbours leaves the degree-five layer. In the new frame the degree-three vertices missing \(x\), apart from \(v\), are exactly these \(u\). Their ordered cover sizes must obey the ordered upper bounds from the previous state. This restriction is combined with the preceding filter in pruebas/linkfinal.py.

Rebuild the catalogue from scratch in this version, with the preliminary calculation from pruebas/linkprop.py and checking \(a\) in descending order starting at 41, sufficient by P16. The result in datos/linkfinal.log for \(g=0\) is

\[
 n\le63-4h .
\]

At the largest order remaining for each calculation there are only four states, each with a single cover. They are possibilities left by the reduction and need not be realizable.

## P27. Combining the population and crossing bounds

For \(g>0\) and \(n\ge37\) apply (7) with \(z=13,e_F=21\) in the minimum frame without enumerating states. After the substitution of P25 it suffices to require

\[
 2l_*+3+\lceil (2(l_*-10)-j_*)_+/4\rceil\le3j_*+21 .
\]

The maxima for \(j_*=0,\ldots,8\) are \(9,10,11,13,14,15,17,18,19\). When \(u=g\) apply this also to the adjusted frame, including the term \(d\) for the deficit in the restricted order. Otherwise retain P16 on the adjusted side. The computation in pruebas/profile25.py gives \(n\le94\) before taking account of the population two steps earlier.

Take the exact exterior of size \(m-3+k\) obtained by deleting the first two vertices of \(X\) in an elimination as in P25. Its complement \(J\) has order \(N+2\), minimum degree five and \(p\) vertices of degree five. For populations \(B,Z\) of degrees seven and eight in \(J\) put

\[
 D=4k+2h-2\epsilon,\qquad p=D+B+2Z .
\]

In returning from \(J\) to \(H\) we remove two vertices each at degree five at the time and retain minimum degree five throughout by P16. Each deletion increases the low population by at most four. Thus

\[
 l_*\le |H_5|-3\le p+5. \tag{8}
\]

For the P16 count, the third vertex used to count an edge of \(L\) needs two parents, so degree-seven vertices with \(r_w=0,1\) make no contribution. For \(r_w\ge3\) one nonparent neighbour has degree seven by P23. Thus for \(r_w=0,1,2,3,4,5\) use contributions \(0,0,20,6,2,0\) respectively to the upper bound for \(2e(L)\). No \(r_w\ge6\) occurs. The net coefficient \(60-10r_w\) minus that contribution is at least ten, while each degree-eight vertex contributes at least \(120-10\cdot8=40\) to the lower bound. Therefore

\[
 6(N+2)\ge61D+10B+40Z\ge61D+10(p-D).
\]

This bounds \(p\) regardless of the sign of \(D\).

Combining the two bounds in pruebas/profile27.py gives the following remaining cases for \(g>0\) in datos/profile27.log.

* \(k=0\), \(g=1\), \(h=0,1\), \(n\le90-6h\).
* \(k=1\), \(g=2\), \(h=0\), \(n\le93\).

Indeed for each \(n\) substitute \(p\le D+\lfloor(6(N+2)-61D)/10\rfloor\) in (8) and run through the allowed high indices and \(d\). Do the same in the adjusted frame when it is also minimum. For \(n<37\), \(k=0\) by P16 and P20 excludes \(h=2\) in even order. This calculation is independent of the \(g=0\) catalogue.

## P28. No exterior capacity at the P25 boundary

At each of the three orders \(n=63-4h\) with \(g=0\), the four final states in P25 have \(z=9\) and a single degree-three exterior vertex \(x\) with \(|S_x|=5\). The pairs of zero-based catalogue index and sole cover mask are \((147,206),(147,214),(221,465),(221,481)\). Every exchange of \(x\) with a member of \(F-S_x\) thus gives a frame with a single degree-three exterior vertex. The degree-four neighbour \(y\) of \(x\) in \(X\) must see all four members of \(F-S_x\), exhausting its four places towards \(H\). For \(Q=\{x,y\}\) this leaves \(b=0\) in (6).

This holds in both frames of every triangle. Hence \(L(j)\le6+\lfloor j/2\rfloor\) and the same bound holds for \(R\) in P25. Adding with the high indices summing to at most eight gives \(a\le26-h\) and \(n\le55-2h<63-4h\). By parity \(n\le61-4h\) for \(g=0\).

## P29. Three deletions and degree-eight witnesses

Let \(U\) maximize at \(m-4+k=t_0-3\) and put \(J=V-U\), \(M=|J|=N+3\). Here \(D=4k+2h-2\epsilon-4\), equal to \(-2\) or \(-4\) for \(g>0\) above order 36 by P27. We have \(M\le50\), and \(M\le49\) if \(D=-4\) and \(g>0\). Write \(P\) for the degree-five vertices in \(J\), \(L\) for the degree-six vertices with a parent in \(P\), and \(R\) for the remaining degree-six vertices. Put \(p=|P|\), \(l=|L|\), \(a=|R|\), \(B=J_7\), \(Z=J_8\), \(r_w=d_P(w)\) and \(d_w=d_L(w)\).

Delete vertices of current degree five. Initially and after one and two such steps the low layer is independent by P1, P16 and P21. After three steps every low edge belongs to a low triangle. Each vertex of \(L\) has a unique parent, and \(L\) is independent since we can delete the parents of any pair. Each member of \(B\) has at most two parents, and if it has two then it sees none of their children, as is seen by deleting both parents.

1. A vertex \(v\in R\) cannot see two siblings in \(L\), since deleting their parent and one sibling would leave a low edge from \(v\) to the other sibling. If it sees children \(i,j\) of distinct parents \(x,y\), there is a neighbour of \(v\) in \(Z\) seeing all of \(x,y,i,j\). After deleting \(x,y,i\), the vertices \(v,j\) are adjacent lows. The third vertex of their triangle cannot be in \(P\), since \(j\) lost its parent, or in \(L\) by independence. A vertex in \(R\) must see \(i\), but would then be low next to \(v\) after deleting \(x,i\). A vertex of \(B\) would see two of \(x,y,i\). It cannot see \(x,y\), since it sees \(j\). If it sees \(x,i\) it becomes low next to \(v\) on deleting \(x,i\), and if it sees \(y,i\) the same holds on deleting \(y,j\). Thus it belongs to \(Z\) and sees all three deleted vertices.
2. If \(v\in B\) has two parents \(x,y\) and sees a child \(i\) of a third parent \(t\), some neighbour of \(v\) in \(Z\) sees \(x,y,t,i\). Delete \(x,y,t\) to make \(v,i\) adjacent lows. A third triangle vertex in \(P,L,R\) is impossible. In \(B\) it would have to see two of the three parents. It cannot include \(t\) since it sees \(i\), but if it sees \(x,y\) it was already low next to \(v\) after the first two deletions.
3. For \(w\in Z\) with \(r_w\ge4\), some other member of \(Z\) sees \(w\) and all its parents. After removing three parents, each edge of \(w\) to a fourth must be triangulated through \(Z\), as a member of \(B\) would require three parents and one of \(L\) two. Among at most four candidate witnesses, if none sees every parent, choose a parent omitted by each and extend to four, impossible. Eight parents leave no place for a partner. Seven would give \(w\) and its partner the same set \(S\) of seven parents, saturating them. No other member of \(Z\) sees four of \(S\), since it would need a different partner and two disjoint pairs with three common parents give a seven-vertex core. Adding \(S\) and the pair to the exterior contributes 15 internal edges, exceeding their aggregate surplus above five of six. By P15 the rest must be 3-degenerate. But it has no first deletion. Each degree-six vertex loses at most one, each degree-seven vertex at most two, and each other degree-eight vertex at most three, while no remaining member of \(P\) loses any.

### Capacity of witnesses

Count the \(5l\) incidences of \(L\) other than their parents. Vertices of \(R\) cover at most \(a+\sum_{v\in R}\binom{d_v}{2}\) since \(d_v\le1+\binom{d_v}{2}\). Members of \(B\) with zero or one parent cover at most seven or six respectively. Assign each child pair in the sum of binomial coefficients to a witness in \(Z\) from rule 1, and each incidence from a two-parent member of \(B\) to a witness in \(Z\) from rule 2.

For \(w\in Z\) with \(r=r_w,d=d_w\), count its \(d\) direct incidences and those assigned to it. At most \(8-r-d-\mathbf1_{r\ge4}\) neighbours remain available for assignments by rule 3. For each neighbour in \(R\) the assigned pairs use at most one child per parent within its neighbourhood and contribute at most \(\binom{\min(r,d)}2\). For each neighbour in \(B\) at most \(d\) are assigned and only if \(r\ge3\). Maximizing

\[
 d+(8-r-d-\mathbf1_{r\ge4})\max\left(\binom{\min(r,d)}2,\ d\,\mathbf1_{r\ge3}\right)
\]

over nonnegative \(d\) with nonnegative multiplier gives \(C_r=8,7,6,9,4,2,1\) for \(r=0,\ldots,6\).

Thus \(5l\le a+7b_0+6b_1+\sum_{w\in Z} C_{r_w}\) with \(b_i\) the number of members of \(B\) with \(i\) parents. Substitution of

\[
 a=M-p-l-|B|-|Z|,\quad l=5p-\sum_{w\in B\cup Z}r_w,\quad p=D+|B|+2|Z|
\]

gives

\[
 M\ge31D+25b_0+20b_1+20b_2+\sum_{w\in Z}c_{r_w},
 \qquad(c_0,\ldots,c_6)=(55,50,45,36,35,31,26). \tag{9}
\]

### Population bounds

Write \(z_i=|\{w\in Z:r_w=i\}|\). Equation (9) gives \(13(p-D)\le M-31D\), whence \(p\le6\) for \(D=-2\) and \(p\le9\) for \(D=-4\), \(g>0\). In these two cases for \(g>0\) the following further rules apply.

* Vertices with six parents form one group with a common parent set \(S\), as two groups give disjoint adjacent pairs with at least three common parents by \(p\le9\). Rule 3 gives at least two in the group. Four would give a core with four common parents. Here and below a pair of centres means an adjacent pair.
* Three six-parent centres are impossible. There are at least two edges among them since each needs a partner, leaving at most two incidences into the rest of \(J\) outside \(S\) and the centres. No other member of \(Z\) sees four of \(S\) by the eight-vertex core obstruction. The remainder is 3-degenerate, since adding \(S\) and the three centres to \(U\) gives at least twenty internal edges on those nine vertices with degree surplus only nine, exceeding P15. A first deletion consumes both available incidences from the centres, since degrees six, seven and eight can lose at most one, two and three neighbours respectively into \(S\), and \(P\) is independent. Remaining members of \(P\) miss the centres. A second deletion is impossible since the first can cause only one further loss per vertex.
* With two six-parent centres and \(p\le7\), every other centre with at least four parents shares at least three of \(S\). Its partner must be one of the first two, so all its parents lie in \(S\). Each six-parent centre has one slot left. If there is a five-parent centre, no further centre with four or more is possible, since two disjoint pairs would then share at least three parents.

Integer substitution in (9), weakening the contribution from \(B\) to \(20|B|\), gives

\[
 p\le4\ (D=-2),\qquad p\le6\ (D=-4),\qquad g>0 .
\]

In the first case \(p=4\) requires \(M\ge43\). The populations loop in pruebas/profile29.py checks these arithmetic implications using only necessary conditions.

### A compulsory loss

Take a minimum frame \(H\) as in P25 and let \(Q\) consist of the first three vertices of an elimination of \(X\). Then \(U=X-Q\) is a maximizer by P21 and \(J=H+Q\) is as above. Removing the vertices of \(Q\) in reverse order increases the degree-five population by at most four per step. If a degree above six is reduced, at least one unit of this increase is lost.

If there is no loss, every member of \(Q\) has original degree five or six in \(J\). The same holds for all vertices of a triangle \(T\) of \(H_5\). None of \(T\) can have degree five by independence of \(P\) and of \(L\). If all have degree six, \(U+T\) has order \(t_0\) and half-cut \(q-1\), hence maximizes. It is 3-degenerate, since otherwise the other side of order \(c+1\) would be 3-degenerate with half-cut \(q-1<c+1+6+h\), against P15. Here \(2+\epsilon-2k>0\) by P27. Thus its complement has minimum degree five by P16. No member of \(P\) sees \(T\), and each degree-six vertex outside \(T\) sees at most one of \(T\). But the three degree-six vertices of \(T\) require three incidences into \(Q\), which includes at least one member of \(P\). This is impossible.

Hence \(|H_5|\le p+11\) and \(l_*\le p+8\) for the P25 prefix. Adding this restriction in each minimum frame to P27, pruebas/profile29.py gives datos/profile29.log with \(n\le88\) in even order, \(n\le78\) if also \(h=1\), and \(n\le83\) in odd order with \(k=1\). The argument imposes no saturation assumption on the population of parents in \(J\).

## P32. The frame with order excess one

Write \(J=H'\), \(Y=X'\) for an adjusted frame of P11 with \(g-u=1\). Then \(J\) has order \(c+2\), minimum degree five and contains the reference triangle in \(F=J_5\). Also \(|Y|=t_0-1\), \(p(Y)=q-1\) and \(Y\) is 3-degenerate. For \(n\ge37\) we claim

\[
 e(F)\le24.
\]

The rules below apply even to edges outside the active part.

### Classification of edges

For \(ab\) in \(F\) the set \(T=Y+a+b\) has order \(t_0+1\), half-cut \(q\) and is 4-degenerate. If \(T\) is 3-degenerate, it is exact and its complement has minimum degree four. Indeed deleting a vertex of degree at most three in \(T\) gives an exact maximizer of order \(t_0\) by P15–P16, whose complement has minimum degree five. The equalities used are at the relevant orders among \(m-1,m,m+1\).

If \(ab\) is in no triangle of \(F\), then \(J-a-b\) has minimum degree four and \(T\) is 3-degenerate. If \(ab\) lies in a triangle, \(J-a-b\) has a degree-three vertex. Thus \(T\) contains a core and by P3 is an entire optimal core, with \(J-a-b\) 3-degenerate. Whenever a degree-three vertex \(x\) in \(Y\) sees just two of a triangle in \(F\), every degree-four neighbour \(z\) of \(x\) in \(Y\) meets that triangle. Otherwise take the pair consisting of the missed vertex and one seen by \(x\). Both \(x,z\) are adjacent tight vertices of \(T\), so by P5 \(z\) sees the third vertex of exterior degree three, impossible. When \(g=1\), this rule applies to every degree-four vertex in \(Y\) and every triangle, since \(T\) is an optimal core of size \(c\). We do not use that extension at \(g=2\).

Thus every vertex of own degree at most three in \(Y\) has degree at least two, sees at least two vertices of each triangle of \(F\) and sees all three if of degree two. For a nontriangular edge \(ab\), some member of \(Y\) has degree three in \(Y+a+b\) by 3-degeneracy and exactness. Both \(a,b\) have degree four there. Thus the witness has degree three in \(Y\) and misses both or degree two and sees exactly one.

For an induced path \(a,b,d\) in \(F\), the set \(Y+a+b+d\) is an optimal core. It is 4-degenerate by removing endpoints then centre. Its half-cut \(q\) is too low for a 3-degenerate set of that size by P15. Thus every degree-three vertex in \(Y\) sees at least one path vertex and every degree-two vertex at least two.

**A degree-two vertex in \(Y\).** Its at most six neighbours in \(F\) cover every edge, including nontriangular edges since \(Y+a+b\) has minimum degree three. Each cover vertex has at most one neighbour in \(F\) outside the cover by the path rule. Summing degrees in the cover gives \(2e(F)\le30+6\).

**Minimum degree at least three in \(Y\).** Write \(W=Y_3\). There are one to four such vertices by degeneracy and the nine incidences from the reference triangle. For \(x\in W\) put \(S_x=N(x)\cap F\). The edges of \(F-S_x\) form a matching \(M_x\) by the triangle and path rules. They are nontriangular in \(F\), and each nontriangular edge belongs to some \(M_x\).

For two distinct edges of \(M_x\) with endpoint set \(E\), the set

\[
 (Y-x)+E
\]

is an optimal core. Its order is \(t_0+2\), it is 4-degenerate and has value \(q\), so the path argument applies again. All four endpoints are tight. By P5 any exterior vertex of own degree at most three has own degree three and sees all four. Such a witness exists. It cannot be \(x\), which retains five incidences into \(J\), or be in \(F\), since it would triangulate a matching edge.

Choose \(z\) of degree at most three in \(Y-x\). For \(k_x=|M_x|\ge2\) its incidences with the endpoints and with pair witnesses total at least \(k_x\) without duplication. At degree at most two in \(Y-x\) it must see two or more endpoints per pair, sufficient by summing. At degree three it must see at least one per pair. To see fewer than \(k_x\) endpoints it must miss one edge and see one endpoint of each other edge. For each pair involving the missed edge it is then tight next to a tight vertex in the above core, so P5 also gives adjacency to a pair witness.

It follows that \(k_x\le4\). Indeed \(z\) has at most four neighbours in \(J\) if of degree four in \(Y\). At degree three it has five but at least one lies in the reference triangle and outside both the endpoints and witnesses. This follows since it sees at least two of that triangle and \(x\) can miss only one.

### Counting edges

For \(W=\{x\}\), removing \(M_x\) leaves triangulated edges covered by \(S_x\). There are at most 21 by the first count in P12, using only maximum degree five, a cover of size at most five and triangles on all edges. It suffices to treat \(k_x=4\). Then \(z\) has degree four in \(Y\) and sees \(x\). The required four incidences exhaust its neighbours in \(J\) on endpoints and witnesses, all outside \(S_x\). Thus each triangle lies in \(S_x\) or has its sole vertex outside \(S_x\) adjacent to \(z\), by the rule for neighbours of \(x\). The union \(T\) of triangles therefore has order at most nine. The remainder \(J-T\) is 3-degenerate since \(T\) contains a triangle. As \(p(J)=q-1\), we have \(e(J)=3|J|-3-s+1\). Subtracting edges incident to \(T\) gives

\[
 e(T)\le2|T|-3+s-1\le16 ,
\]

using \(s=g+h\le2\). This suffices.

Suppose \(|W|\ge2\). If some \(|S_x|\le4\), then \(e(F)\le5|S_x|+k_x\le24\). We may assume all see five in \(F\). Each member of \(S_x\) lies in at most three nontriangular edges since these require distinct matchings from \(W-x\). If \(S_x\) has \(i\) internal isolates, they lie in no triangle and each loses at least two places. Thus

\[
 e(F)\le25-2i-\lceil(5-i)/2\rceil+k_x.
\]

Suppose \(e(F)\ge25\). Then \(i=0\) for every \(x\) or \(i=1\), \(k_x=4\) with equality for the corresponding \(x\). In both cases \(k_x\ge3\) and at least four members of \(S_x\) belong to triangles. Indeed for \(i=0\) at most one place was lost by degrees, and for \(i=1\) all other vertices have degree five. Each of at least four vertices of degree at least four must be in a triangle by the limit of three nontriangular edges per vertex.

For distinct \(x,z\in W\) apply to \(z\) the count for pairs of \(M_x\). All five of its exterior incidences go to \(F\), so it sees no pair witnesses and must see at least \(k_x\) endpoints. Hence

\[
 1\le |I|=|S_x\cap S_z|\le5-k_x\le2 .
\]

Each triangle meets \(I\), since it contains at least two neighbours of \(x\) and two of \(z\). If \(|I|=1\), all triangles together contain at most six vertices, whereas they contain at least \(4+4-1=7\). Thus \(|I|=2\) and \(k_x=k_z=3\).

Equality now holds for both counts with \(i=0\). Each of the two covers has all five vertices of degree five in \(F\) and induces exactly three edges. Put \(A_0=S_x-I\), \(B_0=S_z-I\), both of order three. Each member of \(A_0\) lies in a triangle and sees \(I\). Hence all three edges of \(S_x\) join \(A_0\) to \(I\), and each member of \(I\) sees some member of \(A_0\). Likewise for \(B_0\). Each member of \(A_0\) sees one in \(I\) and at most one outside \(S_z\) by the matching \(M_z\), so sees all three of \(B_0\). Now \(S_x\cup S_z\cup\{x,z\}\) gives a ten-vertex core. Each member of \(A_0,B_0\) already has four neighbours in the union of covers, and each member of \(I\) sees both differences and \(x,z\). This contradicts mass and proves the claim.

### Applying the crossing bound

In P12 with \(g-u=1\), the effective low count \(v\) of the second prefix now satisfies \(2v+3+d\le3j+24\), with \(d\) accounting for the lost incidences in transfers. Adding this to P29 in pruebas/profile32.py gives datos/profile32.log. For \(g=1\) it yields \(n\le82\) at \(h=0\) and \(n\le72\) at \(h=1\). For \(g=2\) the maximum remains \(n\le83\), although \(u=1\) requires \(n\le73\). With P10 and P28 the only range still to consider is \(27\le n\le83\).

## P36. A global alternative for isolates

A maximizer here is a 3-degenerate set \(X\) of order \(t_0\) attaining \(f(t_0)\). Throughout the remaining range every set attaining this maximum is 3-degenerate. For \(k=0\) this is P1. For \(k=1\) the presence of a core would make its complement of order \(m+1\) and half-cut \(q_0\) 3-degenerate, contrary to P15. Its complement \(H\) need not have a low edge.

For \(D=4k+2h-2\epsilon\) as in P27 the following alternative holds over the whole graph.

1. If \(D=2\), some maximizer has an isolate in \(H_5\).
2. If \(D=0\) and no maximizer has an isolate in \(H_5\), each \(H\) has eight or nine degree-five vertices and no degree-eight vertex. Its exterior \(X\) has at most two degree-three vertices, each seeing four or five low vertices of \(H\). If there are two, \(|H_5|=8\) and their covers have size five each, two common elements and union \(H_5\).

### Two steps before a maximizer

Assume no maximizer has an isolate. Take \(U\) maximizing the number of edges at order \(t_0-2\). In \(J=V-U\) use \(P=J_5\), \(B=J_7\), \(Z=J_8\), with sizes \(p,b,z\). We have \(p=D+b+2z\). By P16 and P23, \(P\) is independent and its degree-six neighbours are children of unique parents in \(P\). Write \(L_i\) for the children of \(i\) and \(l=\sum |L_i|\). Each \(L_i\) is independent. Put \(r_w=d_P(w)\). For \(w\in B\), \(r_w\le5\). At \(r_w\ge3\), \(w\) has a partner in \(B\) seeing three of its parents, and at \(r_w\ge4\) a partner sees all its parents. Counting gives

\[
 l=5p-\sum_{w\in B\cup Z} r_w\ge5D+2z.
\]

If \(p\ge2\) delete two distinct parents \(i,j\), leaving the complement of a maximizer by P16. Its low layer is precisely

\[
 (P-\{i,j\})\ \cup\ L_i\ \cup\ L_j\ \cup\ B_{ij},\qquad
 B_{ij}=\{w\in B:w\sim i,\ w\sim j\}.
\]

Every member belongs to a triangle by absence of isolates and P16. Each child of \(i\) sees a member of \(B_{ij}\) since its only other possible low neighbours belong to the independent \(L_j\). Also each triple of parents has two adjacent common neighbours in \(B\), by using the triangle of the third parent after deleting the other two. For every child and every other parent we need a contact with a member of \(B\). The contribution from \(w\) is at most

\[
 a(r_w),\qquad (a(0),\ldots,a(5))=(0,0,5,6,6,4).
\]

Each contact with a child whose parent is seen by \(w\) supplies at most \(r_w-1\) options, and for \(r_w\ge3\) one place goes to the partner in \(B\). Thus

\[
 (p-1)l\le6b,\qquad 2\binom p3\le\sum_{w\in B}\binom{r_w}3\le10b. \tag{11}
\]

At \(D=2\) we would have \(p\ge2\), \(l\ge10\) and \(b\le p-2\), impossible. This proves part 1.

### The case \(D=0\) with at least two parents

Now \(b\le p\) and (11) gives \(p\le7\). For \(2\le p\le5\) we have \(z=0\). Otherwise \(l\ge5p-p(b+z)=p(5-p+z)\). At \(p=2,3,4,5\) this gives respectively \(l\ge8,9,8,5\), against \((p-1)l\le6(p-2z)\).

Two disjoint adjacent pairs of centres in \(B\) cannot have three common parents, which would give a seven-vertex core. For \(5\le p\le7\), all five-parent centres, if any, have the same parent set and number two or three. Each needs a partner with the same five. Two groups would share at least three parents and give the forbidden pairs. Four centres in one group give a core with four parents. For \(p=7\) the second inequality of (11) requires seven five-parent centres. For \(p=6\) it requires at least three since \(2\cdot10+4\cdot4<40\). But the ten triples involving the sixth parent need at least twenty incidences and each of at most three remaining centres contributes at most three to these triples.

For \(p=4,5\) every child sees at least two centres in \(B\). If it saw just one, that centre must see all parents by the pairs involving its parent. In the triangle of this child after each pair of deletions, the other neighbour must be a child of the other parent also seeing the centre. Thus the centre sees at least \(p\) children and \(p\) parents, impossible. With \(z=0\), \(b=p\), the capacity in \(B\) gives

\[
 2l+2e(B)\le 7p-\sum_B r_w=2p+l,\qquad l+2e(B)\le2p.
\]

For \(p=4\) we have \(l\ge4\). If \(B\) has just one edge, its endpoints must see all four parents and the other centres at most two each. Thus \(l\ge8\), impossible. Two or more edges require \(l=4\), yielding \(K_{4,4}\). For \(p=5\) without a five-parent centre, at least three edges in \(B\) are required for the ten triples, and \(l\ge5\), impossible.

For \(p=5\) with a five-parent centre, call centres with at least three parents large and denote their number by \(a\). Each large centre outside the five-parent group must see a group member by the forbidden disjoint pairs. With two group members each has one remaining place so \(a\le4\). With three there is no further large centre, since a fourth joined to the group would give a core with it and three parents of the fourth. In both cases there are at least \(a-1\) edges among large centres. Each child sees some large centre since at most three centres with at most two parents remain and four other parents must be covered. Thus

\[
 15+2a\le l+\sum_{w\text{ large}}r_w\le7a-2(a-1),
\]

impossible for \(a\le4\).

For \(p=3\) there are at least two adjacent large centres seeing all three parents. If the third centre is small, every child must see one of these two and at least seven children need six places. Otherwise there are six children and each of the three large centres has a partner, leaving at most eight places for children. At least four children see just one centre each. A centre seeing any such child needs three places for children of three distinct parents by the preceding triangle argument. At most two centres have those three places, since one must have two neighbours in \(B\). Some centre has two such children. Its three children form a triangle since each single-contact child must see the children of both other parents seeing the same centre. Those three children, three centres and three parents form a forbidden nine-vertex core.

For \(p=2\) both centres must see both parents. Otherwise at least seven children require contact with the only possible common centre, which has just five places. This leaves two common centres and three children per parent.

### Returning to the maximizers

Every edge maximizer at \(t_0-1\) is obtained from a set \(U\) as above by adding a parent, by P1 and P21. For \(p=1\) we have \(b=1,z=0\), leaving four or five lows upon deletion. For \(p=2\), the only other possibility with a parent, four lows remain. In each maximizer \(X\) of order \(t_0\), deleting \(x\in X_3\) returns to this level. The low count there is \(1+|H_5|-d_{H_5}(x)\). Thus \(8\le |H_5|\le9\) by P16 with \(D=0\). This gives the asserted contact sizes and absence of degree eight in \(H\). Any two degree-three vertices of \(X\) can be deleted together by P21. In \(J\) they are parents, so by the case \(p=2\) the lows in \(H\) are the two centres and two triples of children. Each parent sees its children and the centres. A third degree-three vertex would omit three further members of \(H_5\) disjoint from those omitted by each of the other two. Eight vertices cannot accommodate this.

## P37. Excluding four children in the absence of high degrees

Take \(D=2\) in P36 and let \(U\) maximize at \(t_0-2\). Suppose \(J=V-U\) has no degrees seven or eight. It consists of two parents \(P\) of degree five, their ten children \(L\) of degree six and the remaining degree-six vertices \(R\). We prove that no member of \(R\) sees four children. In particular

\[
 |R|\ge17,\qquad N\ge27 .
\]

The sets \(P,L\) are individually independent and each child has just one parent by P16 and the degree-seven witness rule of P27. Each child has five neighbours in \(R\). If \(w\in R\) sees two children, it has an adjacent partner in \(R\) seeing both. Indeed delete both parents and then the first child. After deleting the parents we have a maximizer at \(t_0\) with all children isolated in the complementary low layer. After deleting the first child, P19 requires a triangle in the new low layer on the edge between the second child and \(w\). If \(w\) sees four or more children, it has at most two neighbours in \(R\) and one sees all those children, since two proper subsets cannot cover all pairs.

Here every set of size at most twelve is 3-degenerate. Indeed \(10\cdot5\le6|R|\) gives \(N\ge19\), hence \(n=2N-3+g\ge35\), sufficient by mass. Suppose \(r,s\) are adjacent in \(R\) with a common set \(S\) of four children. If they share a fifth, just choose four. They have at most one common neighbour in \(R\).

### Two alternatives for a triangle

For any triangle \(T\) of degree-six vertices in \(J\), \(p(U+T)=q\), since \(p(U)=q-3\) and the increase is three. Removing the triangle first gives 4-degeneracy. If \(J-T\) has minimum degree four, \(U+T\) is 3-degenerate. If \(J-T\) has a degree at most three, \(U+T\) is an entire core. Indeed if 3-degenerate, at order \(t_0+1\) and value \(q\) it would be exact. Removing a vertex of degree at most three gives a maximizer at \(t_0\) by P1 and P16. Its complement would have minimum degree five by P16, impossible since adding one vertex cannot repair a degree of three. Thus \(U+T\) contains a core, its complement is 3-degenerate and P3 applies.

Let \(S_1\) consist of those \(a\in S\) having a common neighbour with \(r,s\) in \(J\). This neighbour lies in \(R\) by independence of \(L\) and the parent neighbourhoods. If \(S_1\) is nonempty denote the unique possibility by \(t\). Put \(S_0=S-S_1\). For each \(a\in S_0\), the set \(J-\{a,r,s\}\) has minimum degree four. In an elimination of \(U+\{a,r,s\}\) the first vertex \(y_a\) of degree at most three lies in \(U_3\) and misses all three, since each has degree four and \(U\) has minimum degree three by P21. Thus

\[
 H_a=J-\{a,r,s\}+y_a
\]

has minimum degree five. So \(y_a\) sees the parent of \(a\) and the three other children of \(S\), since they were left at degree four. In particular the \(y_a\) are distinct.

If \(t\) exists each \(y_a\) also sees it for the same reason. This exhausts its five neighbours in \(J\). In \(H_a\) both \(y_a\) and any \(b\in S_0-\{a\}\) are low. The edge \(y_ab\) requires a third common low vertex by P16. Among the neighbours of \(y_a\) only the parent of \(a\) is possible since \(b\) misses \(t\) and other children. Thus if \(t\) exists and \(|S_0|\ge2\), all children in \(S_0\) have the same parent.

### Contradictions

* For \(|S_1|=0\) take \(r,s\) and the four children of \(S\). If these split two and two between the parents, add both parents and all four \(y_a\). Otherwise add a parent with at least three children in \(S\) and the \(y_a\) for those children. Each included parent sees its children and their witnesses, each witness sees the parent and three children and each child sees \(r,s\) and at least two witnesses. This gives a core on at most twelve vertices.
* For \(|S_1|=1\) use \(r,s,t\), all four children and the three \(y_a\). Each witness sees \(t\) and three children, and \(t\) sees \(r,s\) and the witnesses. Each child sees \(r,s\) and at least two witnesses.
* For \(|S_1|=2\) use \(r,s,t\), the four children, both \(y_a\) and the common parent of the two children in \(S_0\). This parent sees both children and witnesses. The children of \(S_0\) see \(r,s\), their parent and the other witness. The rest have degree at least four.
* For \(|S_1|=3\) take \(r,s,t\), the only \(y_a\) and the three children of \(S_1\). All edges between the first four and the last three are present and there is no isolate among the first four.
* For \(|S_1|=4\), \(T=\{r,s,t\}\) is a triangle complete to \(S\) without further neighbours in \(J\). By the triangle alternative \(U+T\) is a core, since the vertices of \(S\) drop to degree three. If \(w\in R-T\) sees three of \(S\) it has a neighbour in \(R\) seeing the same three. Indeed each pair needs a partner and each child has a unique remaining neighbour in \(R\) outside \(T+w\). Then \(w\), its partner, \(T\) and these three children give an eight-vertex core. If no such \(w\) exists, \((L-S)+(R-T)\) has minimum degree four, since the children retain five neighbours in \(R\) and each member of \(R-T\) loses at most two neighbours. It is disjoint from the core \(U+T\).

Every case is impossible. Hence \(50\le3|R|\), proving the bounds since \(N=|R|+10\).

## P38. Some high degree is necessary when \(D=2\)

We now exclude the setting of P37. For \(D=2\) the complement \(J\) of every maximizer \(U\) at \(t_0-2\) has a degree-seven or degree-eight vertex.

### An upper bound from a chosen frame

Retain \(P,L,R\) of P37 and let \(r=|R|\). By P16 and the preceding bounds, \(r=N-10<50\). Two children have a common neighbour in \(R\). By P37 there are two adjacent vertices of \(R\) seeing a common child \(x\). Delete its parent and then \(x\) from \(J\) to obtain a minimum frame \(H\) of P16. Its low layer contains that edge and consists of the other parent, the four siblings of \(x\) and its five neighbours in \(R\). All other vertices have degree six.

At the crossing of P11 for any low triangle of \(H\), write \(l,i\) for low and high counts in the first prefix, \(v,j\) for those in the adjusted wing, and \(d\) for the number of transfers in the second prefix. Thus \(l\le7\), \(a=N-3=r+7\) and \(g+h=2\). By P11 and P16,

\[
 i+j\le8-h,\qquad
 a\le10+l+v+d-g-h-\max(0,v+j+d-l-i-2-g).
\]

Indeed \(\lambda_P\le l\), \(\lambda_Q\le v+d\) in the prefix notation. With \(t=l+i+v+j+d\) we have \(p(Z)\ge9+t+h\), \(p(Z)\ge q\) and \(p(W)\ge q+\max(0,v+j+d-l-i-2-g)\). The sum is at most \(q-1+18+l+v+d\). If \(j\ge1\),

\[
 a\le12+2l+i-j-h\le20+2l-2j-2h\le32.
\]

If \(j=0\), then \(2v+3+d\le v+3+14\) by the P11 low-layer excess bound, counting the triangle and two predecessors per low vertex with deficit at least \(d\) in the restricted order. Thus \(a\le29\). In all cases \(r\le25\).

### Neighbours of an exterior vertex

Choose \(y\in U_3\), available by P21, and mark its five neighbours in \(J\). Let \(\alpha,\beta,\gamma\) count marks in \(L,R,P\) respectively. A diamond consisting of two children and two adjacent common neighbours in \(R\) must carry a mark. Indeed for this four-set \(S\), the set \(U+S\) has value \(q\) and order \(t_0+2\), so it contains a core by P15. Removing the children first gives 4-degeneracy, so P3 makes it an entire core. Also each \(K_4\) of degree-six vertices in \(J\) carries at least two marks, by the P37 triangle alternative on each face.

For \(w\in R\) let \(d(w)\) count its unmarked children, at most three by P37. For unmarked \(w\) with \(d(w)\ge2\), each pair of these children requires a marked neighbour of \(w\) in \(R\) seeing both by P37 and the diamond rule.

Distribute the excess \((d(w)-1)_+\) of each unmarked \(w\) to its marked neighbours in \(R\). For two unmarked children send one to a pair witness. For three with a witness to all three send both units to that witness. Otherwise the three pairs have distinct witnesses and each receives \(2/3\).

Each marked \(z\in R\) absorbs at most seven units including its own excess. For \(d(z)\le1\) it receives nothing. For \(d(z)=2\) it receives at most four beyond its own unit. For \(d(z)=3\) it receives from at most three neighbours, and cannot receive two units from all three since \(z\) with them and the three children would form a seven-vertex core. Therefore

\[
 50-5\alpha=\sum_{R}d(w)\le r+7\beta,\qquad
 r\ge15+2\alpha+7\gamma. \tag{12}
\]

Consequently if two adjacent vertices of \(R\) have three common children, each child shares a common neighbour in \(R\) with both vertices. Otherwise the \(y_a\) of P37, obtained in exactly the same way with three children, gives \(\alpha\ge2,\gamma\ge1\) and (12) would require \(r\ge26\).

### Two refinements of the distribution

Suppose an unmarked \(w\) of excess two has a marked neighbour \(z\) seeing its three unmarked children. Each child has a third member of \(R\) seeing it, \(w\) and \(z\). This third vertex is marked by the \(K_4\) rule. Thus with at least two marked witnesses to all three children, split the excess between two such witnesses. With only one, at least two other marked neighbours of \(w\) share the three children as third vertices. Since \(w\) has at most three neighbours in \(R\), one of the other two sees two children. Send one unit to this vertex and one to \(z\). Retaining the other rules, each marked vertex receives at most one unit per neighbour, and only if it sees at least two unmarked children. Its contribution including its own excess is at most \(d-1+6-d=5\). Thus

\[
 r\ge 50-5\alpha-5\beta=25+5\gamma .
\]

Hence \(r=25\) and no \(y\in U_3\) sees any parent.

Now for any adjacent pair in \(R\) with at least two common children, each child shares a common neighbour with both in \(R\), or else we obtain a witness \(y_a\) seeing its parent. For any unmarked \(w\) of positive excess choose two of its unmarked children and a marked witness \(z\) for that pair. For one of these children there is also a third member of \(R\) seeing \(w,z\) and the child. It is marked by the \(K_4\) rule. Distribute the excess of \(w\), at most two, to \(z\) and the third vertex, at most one unit to each. Any recipient sees an unmarked child and at least one marked neighbour in \(R\), so contributes at most \(d-1+6-d-1=4\) including its own excess. Hence \(r\ge25+\beta\) and all marks lie in \(L\). But a pair of children with adjacent witnesses exists and we just showed that it gives a \(K_4\) with three members of \(R\) and one child. It cannot have two marks, a contradiction.

## P39. A single degree-seven vertex does not suffice

For \(U,J\) as in P38 with \(D=2\),

\[
 |J_5|\ge4 .
\]

We first give a count valid also with more centres. Let \(P\) denote the degree-five parents, \(L\) their degree-six neighbours and \(R\) the remaining degree-six vertices. The centres are vertices of degree seven or eight in \(J\). Put \(r=|R|\).

### Children seeing no centre

Let \(M\) consist of children with no neighbours among the centres. By P27 they see no other children and have five neighbours in \(R\). If two of them share a neighbour of \(R\), that neighbour has an adjacent partner in \(R\) seeing both. Remove their parents, one or two distinct vertices, then one child as in P37. Both children are isolates in the low layer after removing their parents, since they see no centres or children. For one parent independence follows from P16. The third low vertex in the triangle required by P16 or P19 can only be in \(R\), having lost the deleted child.

Whenever adjacent \(u,v\in R\) have four common children in \(M\), the only possibility from P37 is a triangle with a third member of \(R\) complete to those four children and having no further neighbours in \(J\). Let \(S\) consist of these four children. To justify this extension of P37 consider the following.

* If \(a\in S\) has no common third neighbour with \(u,v\), then \(J-\{a,u,v\}\) has minimum degree four. Centres lose at most three, parents at most one, and any common neighbour lies in \(R\). The witness \(y_a\) and its contacts follow as before. If a third neighbour of \(u,v\) sees one, two or three of \(S\), the corresponding cores of P37 give contradictions.
* If none of \(S\) has such a third vertex and \(a,b\) are siblings, take \(u,v,S,y_a,y_b\) and their parent. Each child outside the pair sees both witnesses. Each child in the pair sees the parent and the other witness. The rest also have degree at least four.
* If all four parents are distinct, then in \(H_a=J-\{a,u,v\}+y_a\) the witness and the parent of \(a\) form a low edge. A triangle on this edge requires a fifth neighbour of the witness in \(J\), low in \(H_a\) and seeing the parent. It cannot be another parent or a centre, since a centre would have to lose at least three edges and misses \(a\). Thus it is a sibling of \(a\), and missing \(a\) it must see \(u,v\). All four parents require such extra neighbours, whereas \(u\) has only one place left.

The groups of three members of \(R\) forming triangles complete to four children are disjoint in \(R\), since they exhaust every member's degree. Every member of \(R\) seeing at least four children in \(M\) belongs to such a group by pair coverage with at most two neighbours. The mass argument for the small exclusions holds already for \(n\ge27\), since the cores just constructed and those using a third vertex in P37 have order at most ten.

Again fix \(y\in U_3\) and mark its neighbours in \(J\). Let \(\alpha,\beta\) count marks in \(M,R\). Each group of three requires two marks in \(R\). Otherwise the requirement of two marks per \(K_4\) in P38 forces all four children to be marked, yielding a core with the group and \(y\). The diamond and \(K_4\) rules of P38 remain valid for degree-six vertices, since they need only the triangle alternative and those four degrees in \(J\).

Repeat the first distribution of P38 for unmarked children in \(M\). A group of three contributes at most nine excess units in total, covered by its two marks. Outside the groups use the bound of seven in P38. Thus

\[
 r\ge 5|M|-5\alpha-7\beta. \tag{13}
\]

If \(\alpha+\beta\le b\) for all \(y\) and \(r<5|M|-7b+4\), we can replace seven in (13) by five. Indeed two adjacent members of \(R\) with three common unmarked children in \(M\) need a third common neighbour for each child. Otherwise the resulting \(y_a\) marks two members of \(M\), contradicting (13) for this witness. This permits the second distribution of P38, with each group of three still covered by two marks.

### A single degree-seven centre

For \(|P|=3\) there is exactly one centre \(w\), of degree seven by \(D=2\). It has \(s\le2\) parents by P23. Write \(d=d_L(w)\). Then \(|L|=15-s\), \(d\le7-s\) and \(r=N+2-4-|L|\).

**Adjacent children.** If \(ab\) is a child edge, \(s=2\) and \(w\) sees \(a,b\) and their parents \(i,j\) by P27. After removing \(i,j\) the low layer of \(H\) comprises the remaining parent, two groups of four children and \(w\). The edge \(ab\) is active. The P38 calculation for ten lows gives \(N\le35\), so \(r\le20\). Also \(|M|=13-d\ge8\). The set \(U+\{i,a,b,j\}\) is an entire optimal core. The four added vertices induce a path in that order, with incidences into \(U\) numbering \(3,2,2,3\). Thus all are tight, 4-degeneracy holds and the value is \(q\). Apply P15 and P3 as in P38. Each \(y\in U_3\) sees at least one path vertex. Seeing just one makes \(y\) tight next to another tight vertex. Then it must see \(w\) by P5 since \(w\) has exterior degree three. Two marks are spent outside \(M,R\), giving \(\alpha+\beta\le3\). As \(20<40-21+4\), we may use five in (13), giving \(r\ge25\), impossible.

**Independent \(L\).** Now use all children. For \(s=2\) the centre \(w\) sees no children of its two parents, since after deleting both parents an edge to such a child would have no triangle in the low layer. Two children sharing a neighbour in \(R\) require an adjacent partner there, except when \(s=1\) and \(w\) can itself serve. Indeed after removing their parents and then one child, the third vertex of the triangle is either in \(R\) or is \(w\). At \(s=0\), \(w\) cannot drop to five. At \(s=2\) it would have to see at least the remaining child, whose parent differs from both its own. The other child must have the same parent or be adjacent to \(w\) if only one parent of \(w\) was deleted. In neither case does \(w\) lose the required two incidences. At \(s=1\) a partner \(w\) sees both children and at least one has as parent the neighbour of \(w\) in \(P\).

Some pair of children shares a neighbour in \(R\) since \(5|L|-d>r\) by \(N\le42\). If the partner is in \(R\), delete one parent and its corresponding child to activate a low edge. If it is \(w\), use a child of its parent. The two deletions leave at most eleven low vertices. The P38 crossing calculation with \(l\le8\) gives \(a\le34\), \(N\le37\) and \(r\le22\).

The exclusions involving four common children of adjacent members of \(R\) apply with \(L\) in place of \(M\). Independence of \(L\) suffices for the cases with siblings and with a third vertex, and there are only three parents. At \(s=0,2\) every partner belongs to \(R\) and (13) becomes

\[
 r\ge5|L|-d-5\alpha-7\beta\ge65-5-35=25
\]

for \(s=2\), and gives at least \(75-7-35\) for \(s=0\). Here \(\alpha\) counts marks in \(L\), and \(d\) was subtracted in counting incidences of unmarked children into \(R\).

At \(s=1\) allow \(w\) as an additional recipient without requiring a mark. A member of \(R\) seeing at least four children outside the groups of three has \(w\) as a partner seeing all its children. Indeed it has at most two places to cover all pairs and no partner in \(R\) covering all of them. If unmarked, send all its excess to \(w\). For the rest use the first P38 distribution with \(w\) as an option alongside marked vertices in \(R\). The amount sent to \(w\) by each neighbour in \(R\) is at most \((d-1)_+\). If it sees only two of the children it receives at most one unit, or \(2/3\) in a three-way split. Marked recipients in \(R\) with four or more children outside the groups receive at most two units beyond their own excess, since they are adjacent to \(w\) and have at most one further place. Their own excess is at most four. Consequently

\[
 r\ge70-d-35-(6-d)(d-1)_+\ge25.
\]

In every case this contradicts \(r\le22\). Together with P38 this proves \(|P|\ge4\).

## P40. Excluding \(D=2\)

Take the sets \(P,L,R,M\) of P39 in the complement \(J\) of any maximizer \(U\) at \(t_0-2\). Let \(B\) be the degree-seven centres and \(Z\) the degree-eight centres. Put

\[
 p=|P|,\quad l=|L|,\quad r=|R|,\quad z=|Z|,\quad
 p=2+|B|+2z,\qquad r=N+4-2p+z-l .
\]

By P39, \(p\ge4\). By P28, P29 and P32, \(N\le42\). For \(y\in U_3\) mark its five neighbours in \(J\) as in P39.

### Stepping back and excluding degree-eight centres

In \(J+y\) the parents are \(y\) and the unmarked old parents. Their number \(p'\) is at most four by P29, since the parameter there is \(-2\) and the size \(N+3\le45\). This includes \(g=0\) and the lower orders since the P29 population argument needs only the parameter \(-2\), the size bound and the maximizer properties of P21. Thus \(p\le8\) and at most \(8-p\) marks lie outside \(P\).

By P23 each member of \(B\) sees at most five parents. Counting parent neighbours and then children seen by centres gives

\[
 l\ge 10+(10-p)z,\qquad
 |M|\ge5p-7|B|-8z+2e(B+Z)=14-2p+6z+2e(B+Z).
\]

Each edge between centres uses two places, and an incidence from a centre to a parent was already discounted in calculating \(l\). If \(z\ge1\), P39 gives

\[
 r\ge 5(14-2p+6z)-7(8-p)\ge44-3p,\qquad
 r\le36-2p-(9-p)z\le27-p .
\]

This is impossible for \(p\le8\). Hence \(Z=\varnothing\).

From now on every choice of \(y\) leaves at most \(7-p\) marks in \(L\cup R\) and \(p\le7\). Indeed if \(p'\le3\) then at least \(p-2\) parents are marked. If \(p'=4\), the populations \(b',z'\) of degrees seven and eight in \(J+y\) satisfy \(b'+2z'=6\). Each degree-eight vertex has at most four parents. By (9), \(45\ge-62+20b'+35z'\), hence \(z'\ge3\). All these degree-eight centres come from marked members of \(B\), in addition to the \(p-3\) marked parents. Thus \(p\le5\) and even fewer marks remain in \(L\cup R\).

### When two parents activate an edge

Call a pair of parents \(i,j\) activated if removing them leaves a low edge. In that case we have a minimum frame \(H\) by P16. The low count from P36, independently of any assumption about isolates, is

\[
 f=p+8-|N_B(i)\cup N_B(j)|\ge10 .
\]

In the P38 calculation the minimum-wing prefix has at most \(f-3\) lows. Hence

\[
 N\le 15+2f .
\]

Indeed with a high vertex in the other prefix we have \(a\le20+2(f-3)-2\), and otherwise \(a\le10+f-3+14-2\), with \(N=a+3\). Each child edge needs a centre seeing both children and both parents by P27. Also each centre with at least three parents has an adjacent partner with at least three common parents by P23. Two of these parents form an activated pair.

### Counting a selection of children

Let \(b_i\) count centres with \(i\) parents and \(b_*=\sum_{i\ge3}b_i\). We use either of the following selections \(F\) of children.

1. Take all children except those seen by some centre with two or more parents.
2. Choose a set \(I\) of parents containing no activated pair that forms the two parents of a centre with exactly two parents. Take their children except those seen by a centre with at least three parents.

In either selection the children are independent. In the first they see no child at all. In the second, adjacent children would need a common centre seeing their parents. These parents would form an activated pair and be excluded by selection. For two selected children sharing a neighbour \(u\in R\), this neighbour has an adjacent partner seeing both. The partner belongs to \(R\) or \(L-F\), or is a centre with one or two parents. To see this, remove the two parents, or one for siblings. The children are isolates in the new low layer. This is automatic after one deletion or if the pair is not activated. Otherwise the selection prevents contact with a common centre of the parents, and adjacency to another child in the new layer would also require such a centre touching the selected child. Now delete one child. The edge from the other to \(u\) requires a triangle by P16 or P19. Its third vertex cannot be a parent, and was not low before the last deletion since the remaining child was isolated. Thus it sees both children. If in \(L\) it lies outside \(F\) by independence. If a centre it has also lost at least one parent and cannot have three or more by the choice of \(F\).

Fix \(y\in U_3\). Count the five nonparent incidences of each selected child. Each marked child costs at most five. For unmarked children start with incidences into \(R\), allowing one per member of \(R\) without charge. A marked member of \(R\) with \(d\) unmarked neighbours in \(F\) absorbs its own excess \((d-1)_+\). For an unmarked member with \(d\ge2\) assign \(2/d\) per pair of these children to a partner seeing both. The amount assigned totals \(d-1\). A partner in \(R\) or \(L-F\) is marked by the P38 diamond argument.

A recipient seeing \(a\) unmarked selected children receives from any one neighbour in \(R\) at most \((a-1)_+\) since \(\frac2d\binom{\min(a,d)}2\le(a-1)_+\). A marked recipient in \(R\) contributes at most \((7-a)(a-1)_+\le9\) including its own excess. A marked recipient in \(L-F\) has no own excess and receives at most \((6-a)(a-1)_+\le6\). Its mark was not counted in \(F\). Thus the marked children in \(F\) and marked recipients in \(R,L-F\) together cost at most \(9(7-p)\).

A centre without parents has only up to seven direct incidences. A one-parent centre absorbs at most \(a+(6-a)(a-1)_+\le10\) in direct incidences and assignments from \(R\). This concludes the first count. Since a centre with \(i\ge3\) parents touches at most \(6-i\) children,

\[
 5\left(l-5b_2-\sum_{i\ge3}(6-i)b_i\right)\le r+9(7-p)+7b_0+10b_1.
\]

Substituting \(l=5p-\sum i b_i\) and \(\sum b_i=p-2\) gives

\[
 7-p+28b_0+20b_1+5b_*\le r\le42-5p+3b_* .
\]

The upper bound uses \(r=N+4-2p-l\) and at most five parents per centre. Thus \(b_0=b_1=0\) since \(p\ge4\).

For the second selection it remains to count two-parent centres and edges from selected to unselected children. Assign each such edge from an unmarked selected child to a centre seeing both children and both parents. It must have exactly those two parents. If the centre has \(a\) unmarked neighbours in \(F\) and \(b\) neighbours in \(L-F\), its total of direct incidences from unmarked members of \(F\), assignments from \(R\) and assigned child edges is at most

\[
 a+(5-a-b)(a-1)_++\min(ab,5)\le8,\qquad a,b\ge0,\quad a+b\le5.
\]

More than five edges between the children of these two parents would require a \(K_{2,3}\). Its five children, the centre and the parent on the side of three children would form a seven-vertex core. The maxima at \(a=0,1,\ldots,5\) are \(0,5,7,8,8,5\). If the two parents are not an activated pair, the last contribution vanishes and the maximum drops to seven. With \(b_2^0\) the number of these latter centres we get

\[
 5|F|\le r+9(7-p)+8b_2-b_2^0. \tag{14}
\]

### Centres with three or more parents

If \(b_*>0\) there is an activated pair with at least two centres in the union of its neighbourhoods. Hence \(N\le2p+27\). As \(l\ge3p+4-3b_*\), \(2e(B)\ge b_*\) and \(|M|\ge14-2p+2e(B)\), (13) gives

\[
 21-3p+10e(B)\le r\le27-3p+3b_*.
\]

This requires \(4e(B)\le6\), hence \(e(B)=1,b_*=2\). Thus \(31-3p\le r\le33-3p\). With slack at most two we can use five in place of seven in (13) by P39 with \(b=7-p\). Consequently

\[
 r\ge5(16-2p)-5(7-p)=45-5p,
\]

and \(p\ge6\).

The two large centres share at least four parents. Indeed \(r\le31-l\) and \(r\ge31-3p\) require \(l\le3p\). The \(p-4\) two-parent centres and the two large ones must see at least \(2p\) parents with multiplicity. Thus the large ones contribute at least eight contacts. Once one reaches four, P23 requires the other to be its partner seeing all its parents.

Discarding children seeing the large centres leaves at least \(5p-2(p-4)-12=3p-4\) children. To form \(I\) remove at most one parent per two-parent centre. For \(p=6\) each such pair has at least one endpoint among the common parents of the large centres, except possibly a pair between the two outside parents. For intersecting pairs remove the shared parent, losing at most four children. For disjoint pairs when the large centres see exactly four parents we can lose up to six children, two and four. Here \(l=18\) and \(r\le13\). In every other case we lose at most four. The six-loss case in (14) requires \(40\le13+9+16\), impossible. With at most four lost it requires \(50\le15+9+16\), also impossible.

For \(p=7\) there are three pairs. If two intersect remove two parents with at most four children each. If disjoint, at least two pairs meet the four or more shared parents of the large centres. From each of these pairs remove an endpoint with at most two children, and from the third one with at most four. At least nine children remain, and (14) would require \(45\le12+24\). This excludes large centres.

### Only two-parent centres

Now \(l=3p+4\). If no pair is activated use all children in (14) to get \(r\ge17p-29\), contrary to \(r\le42-5p\). If some pair is activated, \(N\le2p+29\), hence \(r\le29-3p\).

For \(5\le p\le7\), two of the \(p-2\) pairs intersect since \(2(p-2)>p\). Remove their common parent and at most one endpoint from each other pair. At most \(3+4(p-4)\) children are lost, leaving \(|F|\ge17-p\). Equation (14) would require

\[
 5(17-p)\le29-3p+9(7-p)+8(p-2)=76-4p,
\]

impossible for \(p\le7\).

It remains that \(p=4\), \(r\le17\) and \(l=16\). If just one centre has its pair activated, remove one of its parents, losing up to four children. Then (14) requires \(60\le17+27+15\). If the two centres share a parent, remove it with at most three children, requiring \(65\le17+27+16\). This leaves two disjoint activated pairs. Now \(|M|\ge6\) and each pair \(i,j\) gives an optimal path \(i,a,b,j\) as in P39. Indeed the unique common centre \(w\) is low after removing \(i,j\) but sees no other parent. Any low edge must lie in a triangle, requiring a child edge \(ab\). Thus every \(y\in U_3\) has two marks in \(\{i,a,b,j,w\}\), all outside \(M\) and \(R\).

The two five-sets are disjoint because each child has just one parent. This uses at least four marks outside \(M,R\), contradicting \(r\ge30-7=23\) from (13).

Thus \(D=2\) is impossible. By P27 and P28 the only remaining possibilities are

\[
 \boxed{\,k=0,\quad
 \begin{cases}
 n\text{ even},& g=1,\ h=0,\ n\le82,\\
 n\text{ odd},&g=0,\ 0\le h\le1,\ n\le61-4h .
 \end{cases}}
\]

## H97. A finite induction from the triangle

### Root and normalization

By P10 and P40, \(m\ge14-\epsilon\), \(k=0\), \(g=1-\epsilon\), \(0\le h\le\epsilon\) and \(s=g+h\). P6 gives a triangle \(K\) of degree-five vertices in the frame \(H\). Each has three neighbours in each of \(L_0=X\) and \(L_1=H-K\). Both sets are 3-degenerate, the second by inheritance after removing an active edge. Their sizes are \(m-1,m-2+\epsilon\). Since \(p(X)=q-1=m+5+h\), its ordinary deficit is \(h\). Removing \(K\) from \(H\) deletes twelve of its \(3|H|-3-s\) edges. Thus the deficit of \(H-K\) is \(s\).

The implementation is pruebas/profile97.cpp. The code constant H equals \(\epsilon\). Normalize the excess by

\[
E(U)=e(U)-3|U|+6+h-\epsilon.
\]

Then \(f_z=-E(L_z)\) starts at \(\epsilon,1\), even for odd order with \(h=0\). With \(a_z=m-|L_z|\), \(C\) the marked set initially equal to \(K\), and \(d_z(v)=|N(v)\cap L_z|\), the table stores for each subset \(S\subseteq C\)

\[
E(L_z+S)=-f_z+e(S)+\sum_{v\in S}(d_z(v)-3).
\]

For \(t=|U|-m\) the surplus bound at depth two is

\[
B(t)=\max(0,2t-\epsilon)-\epsilon\,[-2\le t\le2+\epsilon].
\]

The brackets indicate a truth value of zero or one. P1, \(h(m-2)=h\) and complement symmetry give the subtraction throughout this interval. To see the equality directly, let \(J\) maximize at \(t=m-2,m-1\) and put \(K'=V-J\). By P1 the latter has minimum degree at least five. At minimum degree six or more, \(2e(J)\le6t-12\) and cut equality would give

\[
  2t+12\le8t-2e(J)=8|K'|-2e(K')\le2|K'|,
\]

impossible since \(|K'|\le t+5\). A degree-five vertex in \(K'\) contributes three edges into \(J\), attaining the growth bound of P1. Thus \(h(m-2)=h(m-1)=h(m)\) as also seen in P16. Outside this interval use \(h\le\epsilon\) and nonnegative ordinary deficit up to \(m\).

For \(S\) alone use the ordinary bound at the smallest possible \(m\), namely \(3|S|-6+\mathrm{small}(|S|)\) where \(\mathrm{small}(l)=\max(0,2(l-14+\epsilon)-\epsilon)\), also when testing a proposed new row. The remainders have at least four vertices before testing a row since the program fails at \(a_z>10-\epsilon\). Both sides of every such query then have at least three. A marked core of size at most \(11-\epsilon\) is impossible since \(3(11-\epsilon)<n+6\).

### Forced low degrees and disjunctions

For \(Y=L_z+S\), \(\bar Y=V-Y\) and \(r=m-|Y|\) there are three sufficient tests for 3-degeneracy of \(Y\).

1. If \(r\ge1-\epsilon\) and \(E(Y)\ge-\epsilon\), then \(|\bar Y|>|Y|\) and \(|\bar Y|\ge m\). A core in \(Y\) would force \(p(Y)=p(\bar Y)\ge|\bar Y|+6+h\) by P15, against \(p(Y)\le |Y|+6+h\).
2. If \(r\ge-\epsilon\) and \(E(\bar Y)>-\epsilon\), then \(|\bar Y|\ge m\) and \(p(\bar Y)<|\bar Y|+6+h\). P15 forces a core in \(\bar Y\).
3. If \(E(\bar Y)>0\) we have \(e(\bar Y)>3|\bar Y|-6\) directly, again forcing a core there.

Peel marked vertices of degree at most three while keeping the remainder intact. If a nonempty marked set \(W\) stays blocked, some vertex of the remainder has degree at most three in \(L_z+W\). For \(W=\varnothing\) always include that demand by inheritance. Also consider cuts with nonempty blocked marked sets on both sides. Without a low-degree witness from one of the two remainders there would be two disjoint cores. Keep the union of the two option lists in this case. Different cuts can use witnesses on different sides.

### Rows and induction

A demand must be witnessed by a vertex \(x\) of some remainder \(z\) with own degree \(d\le3\), marked neighbourhood \(Q\) and \(u=8-d-|Q|\) neighbours in the opposite remainder. Removing it gives \(f'_z=f_z+d-3\) and \(a'_z=a_z+1\). Since \(a_z\ge1\) and \(B(t)\le0\) at \(t\le0\), removal and insertion into the opposite side imply \(3-f_z\le d\le3\) and \(0\le u\le3+f_{1-z}\). Inductively \(f_z\in\{0,1\}\) and \(Q\ne\varnothing\). Enumerate all these degrees and subsets of positions with available capacity. At extension subtract one from \(d_z(v)\) at each \(v\in Q\), leave all other old contacts unchanged and record \(d,u\) on the new marked row. Its marked neighbours are exactly \(Q\). A witness for a blocked marked set \(W\) must satisfy \(d+|Q\cap W|\le3\), imposed separately on each side in the disjunctive case.

For every \(S\subseteq C\) of order \(l\) impose the following prospective tests.

\[
\begin{aligned}
 e(S)+|Q\cap S|&\le3l-3+\mathrm{small}(l+1) &&(l\ge2),\\
 E(L_{1-z}+S)+u+|Q\cap S|-3&\le B(l+1-a_{1-z}),\\
 E(L_z+S)+3-d-|Q\cap S|&\le B(l-1-a_z).
\end{aligned}
\]

Compute the first two by minima over supersets of \(W\subseteq Q\), and the last by maxima over subsets of \(W\cup(C-Q)\). In each test \(W=S\cap Q\) checks \(S\) exactly. All other applicable comparisons for \(S\) weaken the corresponding inequality. The constant ten for \(l<2\) imposes no restriction.

List cost only orders the demands. For symmetry reduction group rows having equal contacts and the same adjacencies outside the pair. They admit transposition, hence all permutations within such a class. In each group replace the mask by an initial segment of the same cardinality. The key reserves fifteen bits for these positions, then stores the integer \(d+4z\), which separates remainder and degree. Group only options admissible for the chosen demand. Child states are isomorphic even when exchanging an initial row with a later one, since no filter retains a distinguished role for \(K\). This reasoning requires no symmetry of the original graph. Every realization forces a realizable child up to the allowed permutations, and each extension increases the marked order by one.

### Exhaustion records

| Arguments | Calls | Extended | Rejected leaves | Order 14 | Order 15 |
|---|---:|---:|---:|---:|---:|
| 0 2 | 2,764,530 | 403,871 | 2,360,659 | 882 | 0 |
| 1 2 | 894,521 | 165,371 | 729,150 | 26 | 0 |

A rejected leaf violates a necessary inequality or leaves some demand with no witness. An interrupted or unresolved branch cannot be counted as such a leaf. The engine returns failure if a call exceeds the three-million-node limit, a remainder parameter exceeds its permitted bound, or a live branch reaches fifteen marks. Only normal termination with the line “tree exhausted” counts. Both trees are exhausted before marked order fifteen. Induction from the leaves excludes both roots. Indeed any realization passing the local tests would give a witness of the selected demand and hence a realized child up to the symmetry just proved.

### Conclusion

P10 covers orders 16 through 26. At every remaining order P40 and parity specify one of the two excluded roots, including odd order with \(h=0\). Therefore the cores cannot all intersect pairwise. The anchoring argument extends two disjoint cores to the required nontrivial internal partition.

### Verification material

The source archive FINAL_PROOF/candidate.zip contains the programs under pruebas and the transcripts under datos. The accompanying English guide REPRODUCIBILITY/README.md gives build and replay commands, with a second implementation for H97. The mathematical arguments in this supplement identify the necessary rejections and why a hypothetical exception would survive some representative at each step. The companion project proves the full theorem in Lean 4.

### The Lean proof and the scope of its certificates

The declarations \file{BL.banLinial} and \file{BL.viaCheckpoint} both have type \file{BL.Target}. They share seven checked certificates. For orders 17 through 105, the first proof uses the profile exclusions directly. The second applies two normal profiles to orders 17 through 26 and to 28 residual tables, and five other profiles to the exceptional parameter ranges. Both proofs use separate arguments for order 16 and for orders at least 106. This accounts for the difference between the seven certificates and the P10 and H97 computations in this supplement.

The soundness theorem \file{BL.Mask.accept_sound} justifies the checker. The seven evaluations use \file{native_decide}, so \file{Lean.ofReduceBool} appears in the final axiom reports. Correct evaluation depends on the Lean compiler, interpreter and runtime. See LEAN/README.md for reproduction instructions and LEAN/OBLIGATIONS.md for the precise dependencies. The separate C++ check is an additional internal control. No external review is claimed.
