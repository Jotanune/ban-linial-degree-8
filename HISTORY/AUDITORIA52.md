## A52. Exclusión bajo unicidad y consecuencia para P57

**VALID_WITH_SCOPE.** Auditoría independiente del certificador sobre P76 en ACTIVE_PROOF.md, versión cb5e27e0a412d1ec8e6f (prefijo SHA-256). Se presuponen P1–2, P16, P40, P44, P56 y P74–75, y la primera parte de la observación de A51. En todo el informe \(n=2m,\ m\ge14,\ h=0,\ g=1\) y rige \(\mathcal U_0\), es decir, cada máximo de \(m-1\) tiene un único grado tres. Se trabaja por contradicción bajo la inexistencia de dos cores disjuntos.

### Verificación de P76

1. En las dos orientaciones, \(R+p\) tiene once aristas y cada grado tres del ala correspondiente ve a p por P75. P74 da dos o tres contactos en R. Dos vértices opuestos con tres contactos cada uno excederían \(f(8)=18\). Por A51 se puede tomar \(x\in B_3\) que ve sólo a c,d en R, y \(Q=\{c,d,x\}\) no se completa entre los seises. En efecto un cuarto vértice no vería a e,i,j por P56 y agotaría los contactos de c,d. La compañera tendría que conservar a c o d y usar a e,i o j, que no ven ni a x ni al cuarto vértice. Al retirar Q los cuatro e,i,j,p bajan a cuatro. El cambio de P75 da \(y\in A_3\) que ve a los cuatro y omite Q. Se obtienen \(11+3+4=18\) aristas en C.
2. En \(X=A-y+Q\) cada miembro de Q conserva grado cuatro. En el complemento, y,e,i,j,p tienen grado cinco y forman la rueda especificada. El grado tres z de X pertenece a \(A-y\) y omite Q por el mínimo tres en \(A-y\). Cubrir las aristas con sólo tres contactos en C obliga a ver el centro y un par de vértices opuestos. Por ello \(d_A(z)=4\). Todo grado tres w de \(X-z\) es vecino de z por unicidad, así que pertenece a A. Los dos vértices opuestos omitidos por z tienen tres contactos cada uno en \(X-z\) y, por P56, los dos son vecinos de w. Ya hay tres contactos en \(C+z\), de orden nueve con 21 aristas. La cota \(f(10)=24\) impide otros. En particular w omite y y Q, de donde \(d_A(w)=4\).
3. En \(A+R\), complemento del máximo \(B+p\), i tiene vecinos exactamente \(c,d,e,y,t\). El vértice t es de grado seis con padres i,u, pues \(tu=zw\) es arista, y u tiene sus cuatro vecinos de A y sólo e en R. Añadiendo i a \(B+p\), la arista baja tu necesita un tercero. No era padre por independencia de los padres y, por tanto, era de grado seis vecino de i. Entre los vecinos de i, c,d,e omiten a t y sólo uno de t,u ve a y. No hay tal tercero. Esto confirma la contradicción sin usar resultados de la rama impar. La primera alternativa de P57 queda excluida.

### Extensión. La segunda alternativa de P57 también conduce a contradicción

Sean \(E,J,i,j,u,v\) los de P57, con \(E\) máximo de \(m-2\), \(J=V-E\), i,j padres y u,v seises adyacentes vecinos de ambos. **Todo \(y\in E_3\) ve a u o a v.**

Supongamos que y omite a ambos. Por P56 ve a todos los padres. Escribamos \(T=E-y,\ Q_i=\{i,u,v\},\ Q_j=\{j,u,v\}\). En \(J+y\) los dos triángulos son de seises y ninguno se extiende por P76. Se aplica el cambio de P75 a los dos. Para cada uno existe \(z_i\in T_3\) que omite \(Q_i\) y ve a y,j, pues estos últimos bajan a cuatro al retirar \(Q_i\). Simétricamente \(z_j\in T_3\) omite \(Q_j\) y ve a y,i. Son distintos e independientes. Sean \(Z=\{z_i,z_j\}\) y r el tercer vecino de y en E. No se presupone que los testigos elegidos sean únicos.

El máximo \(X_i=T-z_i+Q_i\) de tamaño \(m-1\) tiene un único grado tres \(x_i\). Los tres de \(Q_i\) conservan grado cuatro. Por el mínimo tres de \(T-z_i\), \(x_i\in (T-z_i)_3\) y omite \(Q_i\). Además \(z_j\) tiene grado cuatro en \(X_i\) porque ve a i y omite u,v. En \(T-z_i\), \(z_j\) y \(x_i\) son grados tres distintos, luego no se ven. Se concluye que \(x_i\in(T-Z)_3\). Lo mismo vale para \(x_j\).

Si \(x_i=x_j\), omitiría \(z_i,z_j,Q_i,Q_j\) y tendría grado tres en T. Todo grado tres de T que omite \(Q_i\) ve a j, ya que retirarlo de \(T+Q_i\) deja un máximo de \(m-1\) y j tenía grado cuatro en el complemento. Imposible. Así \(x_i,x_j\) son distintos e independientes en \(T-Z\). El conjunto
\[
 D=T-Z-x_i-x_j
\]
es saturado de tamaño \(m-7\ge7\), pues las cuatro retiradas pierden tres aristas cada una.

Si \(x_i\ne r\), omite a y porque los únicos vecinos de y en T son \(z_i,z_j,r\). Entonces y es padre en el complemento del máximo \(X_i-x_i\) de tamaño \(m-2\). Por P56, todo grado tres de este máximo debe ver a y. Los únicos posibles vecinos de y allí son \(i,z_j,r\). Tanto i como \(z_j\) conservan grado cuatro, de modo que r tiene grado tres en \(X_i-x_i\). Por unicidad en \(X_i\) se cumple \(r\sim x_i\). La misma implicación vale con j.

Por independencia de \(x_i,x_j\), r no puede coincidir con uno de ellos, ya que sería vecino del otro. Por tanto r pertenece a D y ve a ambos. Pero en \(X_i-x_i\) tiene grado tres y al pasar a \(D\subseteq X_i-x_i\) pierde al menos a \(x_j\). Contradice el mínimo tres de D.

### Consecuencia local

Si en J existe una pareja u,v como en P57, por P56 hay al menos cuatro padres y todo \(y\in E_3\) los ve a todos. Sólo tiene cinco vecinos en J y debe tocar la pareja. Se deduce que hay **exactamente cuatro padres**, el resto de J es de grado seis por P2, y para cada y su único contacto fuera de los padres pertenece a todas las parejas de seises adyacentes con al menos dos padres comunes. P42 asegura que hay algún máximo E con una pareja así. Esta conclusión no prueba la imposibilidad de \(\mathcal U_0\).
