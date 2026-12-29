# P11 crossing correction for A60 and A61

The frozen audit and the sources it reviewed are preserved. For both routes the following amendment supersedes the strict-jump paragraph in the frozen P11 and the naming of the two cases in P12. The correction changes no numerical bound, program, search input or transcript.

The argument choosing \(i=\max(u(j+1),v(j))\) cannot infer \(i<u(j),v(j+1)\) from monotonicity. For instance, take \(u=(3,2,2,0)\), \(v=(0,1,3,3)\), \(j=1\). These sequences satisfy the endpoint and monotonicity conditions and have no tie. The suggested index is \(2=u(j)\). This is a counterexample to the numerical inference only. It makes no claim of graph realizability.

Use \(i=\min(u(j),v(j+1))-1\) at a strict jump. Both terms are positive. Now Z is 3-degenerate, and deleting the next B vertex from W leaves a 3-degenerate set. If \(u(j)\le v(j+1)\), adding the next A vertex to Z creates a core. Otherwise \(u(j+1)\le i\) and adding the next B vertex creates a core. The complement of Z becomes 3-degenerate on deleting the chosen vertex.

If \(v(j)\le i\), W contains a core. Otherwise \(i+1=v(j)\) follows from \(v(j)<u(j)\) and \(v(j)\le v(j+1)\). Then W is 3-degenerate and adding the next A vertex creates a core. The same second possibility holds for W in the original tie case. These two alternatives about W, independently of the vertex used for Z, give precisely the bounds in P12.

The second agent checking the English text independently reviewed the threshold inequalities and the two uses of sparsity. The kernel proofs in Grid.lean cover the threshold choice, the graph-level construction and both penalty bounds. The correction does not establish a simultaneous pivot as used in exploratory P14. P14 lies outside both dependency graphs and that auxiliary claim must not be used without a separate argument. The acceptance of the computer-assisted proof is understood with this amendment.
