## A53. Exclusión de la unicidad universal en la rama par

**VALID_WITH_SCOPE.** Auditoría independiente del certificador sobre P78–P80 de ACTIVE_PROOF.md, versión corregida a5db6c439902e53158da (prefijo SHA-256). Ámbito de P40 en orden par, \(n=2m,\ m\ge14,\ h=0,\ g=1\), bajo la inexistencia de dos cores disjuntos. Se presuponen P1–2, P16, P42, P56 y P75–P77. La hipótesis de contradicción \(\mathcal U_0\) es que **cada** máximo de orden \(m-1\) tiene un único grado tres.

### P78 y dependencia mínima para P80

La exclusión de triángulos entre los seises vecinos de un padre i es correcta. Si \(y\in E_3\) omite el triángulo, al añadir y a J sube i a seis y se conserva la clique entera en la capa seis, contra P76. Si y toca a a, su único contacto fuera de los padres, al retirar \(C=\{i,b,c\}\) bajan a cuatro los grados de y y a. El cambio de P75 obliga al testigo t a ver ambos. Los dos contactos de a en E se agotan en y,t. En \(X=T-t+C\) y también en \(X-z\), a sólo ve a C, cuyos miembros conservan grado cuatro. Así a es padre fuera del máximo \(X-z\) y ningún grado tres de éste lo ve, contra P56. En \(J-i\) toda arista baja necesita un triángulo bajo y éste contiene exactamente un padre original, por independencia y por la exclusión recién comprobada. Sus dos seises originales comparten al menos dos padres, incluido i.

**Para excluir \(\mathcal U_0\) se puede omitir P78 entera.** Basta fijar E de P42 y el quinto contacto u de algún \(y\in E_3\) según P77. Hay exactamente cuatro padres, el resto de J es de grado seis, y \(S=N_J(u)\cap P\) tiene al menos dos miembros. Para cada par \(i,j\in S\), en \(J-i\) la arista baja uj necesita un tercero. Por independencia de los padres sólo sirve un seis original vecino de u,i,j. Se puede tomar W como el conjunto de los testigos elegidos, sin repetirlos. Para todo \(v\in W\) vale \(d_S(v)\ge2\) y \(1\le w\le6-s\). No hace falta clasificar los demás seises ni probar que W sea independiente. Para la versión más amplia de W escrita en P78, el mismo argumento aplicado a un seis distinto de u con dos padres fuerza que su compañero sea u por P77. Por tanto todos sus padres están en S. Ambas versiones son suficientes.

### P79. Dos triángulos con arista común

En la versión anterior 27bff93d50260ff799d7, retirar j de grado cuatro de \(J-C_i\) dejaba \(3m-10\) aristas, una menos que \(f(m-1)\). La versión auditada repara el paso. El exterior \(T+C_i+j\) tiene \(3m-2\) aristas y supera el límite \(3m-3\) de un 3-degenerado. Por tanto \(J-C_i-j\) es 3-degenerado, suficiente para hallar b de grado cuatro en el core \(J-C_i\) y vecino de j.

El segundo core exige \(4\le3+[bi]\), de modo que b es común a ambas listas de cuatros. Los testigos de P75 son distintos, pues cada uno ve la punta que el otro omite, e independientes por saturación de T. Al ver b a ambos tiene grado en J a lo sumo seis. Con cinco, b toca a i,j y omite u,v. En el complemento de \(T+b\) los centros son seises con padres comunes i,j y b es grado tres exterior, contra P77. Con seis, b gasta en ambos testigos sus dos plazas en T. En \(X=T-z_i+C_i\), los tres de \(C_i\) y \(z_j\) son cuatros. El único grado tres x de X omite \(C_i\) y \(z_j\), este último porque los dos tienen grado tres en el saturado \(T-z_i\). Al quitar x, b es padre y sólo ve a tres cuatros del máximo \(X-x\). P56 lo impide.

### P80. Recuento exacto

Tomando \(v\in W\) e i padre común de u,v, el máximo \(E+i\) tiene orden \(m-1\). Al añadir u,v se ganan siete aristas, alcanzando \(3m-2\) en \(m+1\) vértices. Como en P79 el exterior es 3-degenerado y contiene D. En \(J+y\) los padres de D suben a seis y los demás vértices de D conservan grado seis por P77. Por P79 no hay dos triángulos con arista común en D, incluso como subgrafo no inducido. En los últimos cinco vértices de un pelado hay a lo sumo seis aristas. Con triángulo se cuentan \(3+1+1+1\), y sin él se aplica Mantel. Así \(e(D)\le3|D|-9\), con \(|D|\ge9\).

Sea \(U=S+u+W\). La independencia de los padres y las incidencias de u dan
\[
 e(U)=s+w+t+e(W),\qquad \sum_{v\in U}d_J(v)=5s+6(w+1).
\]
Al retirar U las aristas internas se pierden una sola vez. Como \(e(J)=3|J|-2\),
\[
 \begin{aligned}
 e(D)&=3|J|-2-5s-6(w+1)+s+w+t+e(W),\\
 3|D|-6-e(D)&=s+2w-1-t-e(W)\le s-1\le3 .
 \end{aligned}
\]
El pelado exige igualdad en toda la cadena. Se necesitan \(s=4,\ t=2w,\ e(W)=0\). Como cada testigo cubre sólo una pareja de S y \(w\le2\), no se pueden cubrir las seis. Esto excluye \(\mathcal U_0\).

Cada máximo de \(m-1\) posee algún grado tres. Su unicidad universal queda refutada, luego existe uno con dos o más. Retirar dos de éstos pierde seis aristas por independencia y deja dos grados cinco en el complemento del máximo de \(m-3\). En sentido inverso dos padres de ese complemento son independientes por P1 y permiten añadirlos ganando seis aristas. No se ha excluido la existencia de un contraejemplo par con esta multiplicidad.
