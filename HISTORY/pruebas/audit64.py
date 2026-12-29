"""A44. Segundo cálculo de (19), por columnas etiquetadas y programación dinámica."""
from functools import lru_cache
from itertools import combinations_with_replacement, product


def incidences(t, z):
    """Una columna por padre, con un bit por vértice alto adicional."""
    b = 1 + t - 2*z
    available = (3, 2, 2, 2) + (5,)*t
    domains = [[m for m in range(1 << (b+z)) if m.bit_count() <= c]
               for c in available]
    for columns in product(*domains):
        rows = tuple(sum(1 << i for i, x in enumerate(columns) if x >> j & 1)
                     for j in range(b+z))
        valid = True
        for j in range(b):
            mask = rows[j]
            if mask.bit_count() > 4 or (mask & 15).bit_count() > 2:
                valid = False
                break
            if mask.bit_count() >= 3 and not any(
                    k != j and mask & ~rows[k] == 0 for k in range(b)):
                valid = False
                break
        if valid:
            children = tuple(c - x.bit_count() for c, x in zip(available, columns))
            yield rows, children


@lru_cache(maxsize=None)
def marks(degree, mask, repeated, children):
    """Multiconjuntos de padres de hijos marcados. La fila vacía siempre vale."""
    parents = [i for i in range(len(children)) if mask >> i & 1]
    out = [(0,)*len(children)]
    if degree == 7 and len(parents) not in (1, 2):
        return out
    if degree == 8 and len(parents) < 2:
        return out
    for count in range(1, degree-len(parents)+1):
        for selection in combinations_with_replacement(parents, count):
            hit = tuple(selection.count(i) for i in range(len(children)))
            if any(hit[i] > children[i] for i in parents):
                continue
            if degree == 7 and len(parents) == 2:
                i, j = parents
                a, b = hit[i], hit[j]
                if min(a, b) == 0 or max(a, b) >= 4:
                    continue
                if (a, b) == (1, 1) and not repeated:
                    continue
                if ((a, b) == (3, 1) and i >= 4) or ((a, b) == (1, 3) and j >= 4):
                    continue
            out.append(hit)
    return out


def minimum(t, z, rows, children):
    # Para un vector residual basta maximizar las plazas restantes K.
    b = len(rows)-z
    states = {children: 0}
    for j, mask in enumerate(rows):
        degree = 7 if j < b else 8
        repeated = rows[:b].count(mask) >= 2
        places = degree - mask.bit_count()
        after = {}
        for hit in marks(degree, mask, repeated, children):
            slack = places - sum(hit)
            for old, slots in states.items():
                new = tuple(max(0, v-k) for v, k in zip(old, hit))
                after[new] = max(after.get(new, -1), slots+slack)
        states = after
    best = None
    for rem, slots in states.items():
        # A lo sumo dos del grupo cero, dos por cada hijo externo
        # salvo una posible tercera incidencia en un solo hijo externo.
        extra = sum(rem[4:])
        upper = min(6, min(rem[0], 2) + 2*extra + int(extra != 0))
        bare = max(0, 5*sum(rem) - slots - upper)
        # Contar directamente los tres distinguidos, altos adicionales,
        # padres, hijos y grado seis sin padre y restar cuatro a |J|.
        size = 3 + len(rows) + len(children) + sum(children) + bare - 4
        assert size == 4 + 2*t - z + sum(children) + bare
        item = size, rem, slots, upper, bare
        if best is None or item < best:
            best = item
    return best


def verify(t):
    all_count = forms = 0
    optimum = None
    for z in range((t+1)//2+1):
        b = 1 + t - 2*z
        seen = set()
        labelled = 0
        best = None
        for rows, children in incidences(t, z):
            labelled += 1
            # La normalización sólo cuenta formas. Se calcula cada etiquetado.
            seen.add((tuple(sorted(rows[:b])), tuple(sorted(rows[b:]))))
            result = minimum(t, z, rows, children)
            item = result[0], rows, children, result[1:]
            if best is None or item < best:
                best = item
        all_count += labelled
        forms += len(seen)
        optimum = best[0] if optimum is None else min(optimum, best[0])
        print(f"t={t} B={b} Z={z} labelled={labelled} forms={len(seen)} "
              f"min={best[0]} masks={best[1]} children={best[2]} "
              f"(free,K,Kprime,D)={best[3]}", flush=True)
    print(f"TOTAL t={t} labelled={all_count} forms={forms} "
          f"lower={optimum} upper={25+t} difference={optimum-25-t}", flush=True)
    assert optimum > 25 + t


if __name__ == "__main__":
    for t in (0, 1, 2):
        verify(t)
