"""Generate untrusted H97 interval trees. Lean checks every rejection and retention."""
from dataclasses import dataclass
from math import comb

def count(mask):
    return mask.bit_count()

def labels(mask):
    return [i for i in range(mask.bit_length()) if mask & (1<<i)]

def show(mask):
    return '{'+','.join(map(str,labels(mask)))+'}' if mask else '∅'

@dataclass
class Table:
    parity: int
    a: list
    f: list
    contact: list
    edges: list
    ex: list

    @staticmethod
    def initial(e):
        edges=[comb(count(s),2) for s in range(8)]
        return Table(e,[1,2-e],[e,1],[[3]*3 for _ in range(2)],edges,
                     [[x-d for x in edges] for d in (e,1)])

    def child(self,z,d,q):
        u=8-d-count(q)
        a,f=self.a[:],self.f[:]
        a[z]+=1
        f[z]+=d-3
        c=[r[:] for r in self.contact]
        c[z].append(d)
        c[1-z].append(u)
        for i in labels(q):
            c[z][i]-=1
        hits=[count(s&q) for s in range(len(self.edges))]
        edges=self.edges+[x+h for x,h in zip(self.edges,hits)]
        ex=[None,None]
        ex[z]=[x+3-d-h for x,h in zip(self.ex[z],hits)]+self.ex[z]
        ex[1-z]=self.ex[1-z]+[x+u+h-3 for x,h in zip(self.ex[1-z],hits)]
        return Table(self.parity,a,f,c,edges,ex)

    def plan(self,side,blocked=0):
        rows=[]
        e=self.parity
        def surplus(t):
            return max(0,2*t-e)-(e if -2<=t<=2+e else 0)
        def walk(z,d,l,h):
            if (z!=side or not h or any(self.contact[z][i]<=0 for i in labels(l))
                or d<3-self.f[z] or d+count(l&blocked)>3 or count(l)>8-d
                or 8-d-count(h)>3+self.f[1-z]):
                return '.capacity'
            for s,edges in enumerate(self.edges):
                b=count(s)
                if ((b>=2 and edges+count(s&l)>3*b-3+max(0,2*(b+1-14+e)-e))
                    or self.ex[1-z][s]+8-d-count(h)+count(s&l)-3>surplus(b+1-self.a[1-z])
                    or self.ex[z][s]+3-d-count(s&h)>surplus(b-1-self.a[z])):
                    return '(.sample '+show(s)+')'
            if l==h:
                rows.append((z,d,l))
                return '.retain'
            i=labels(h^l)[-1]
            return f'(.fork {i} {walk(z,d,l,h^(1<<i))} {walk(z,d,l|(1<<i),h)})'
        tree=[walk(z,d,0,len(self.edges)-1) for z in range(2) for d in (2,3)]
        return rows,tree

def choose(e,q):
    g=Table.initial(e).child(0,3,q)
    return min(((*g.plan(z),z) for z in range(2)),key=lambda a:(len(a[0]),sum(map(len,a[1]))))

def generate():
    print("""import Intervals
import Excess
open Finset BL.Graph BanLinial.Reflection BanLinial.Reflection.H97
namespace BL.Uniform
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
""")
    for e in range(2):
        for q in (6,7):
            name=f'{e}{q}'
            rows,tree,z=choose(e,q)
            side=str(bool(z)).lower()
            vs=','.join(f'({side},{d},{show(m)})' for _,d,m in rows)
            print(f"""def rows{name} : List (Bool × ℤ × Finset Label) := [{vs}]
def plan{name} : MaskPlan := fun z d =>
  if z then (if d = 2 then {tree[2]} else {tree[3]})
  else (if d = 2 then {tree[0]} else {tree[1]})

theorem masks{name} : intervals (child {e} {show(q)}) (single {side} ∅)
    plan{name} (listed rows{name}) = true := by decide +kernel

theorem next{name} (a : Projects (child {e} {show(q)})) :
    ∃ r ∈ rows{name}, Projects (takeAt 4 (child {e} {show(q)}) (decode r)) :=
  listedStep 4 (.rest {side}) plan{name} rows{name} (by decide) (by decide) rfl masks{name} a
""")
    print("""def fifth (e : ℕ) (Q : Finset Label) (rows : List (Bool × ℤ × Finset Label)) :=
  ∃ r ∈ rows, Projects (takeAt 4 (child e Q) (decode r))

def remainingRows (e : ℕ) :=
  if e = 0 then fifth 0 {1,2} rows06 ∨ fifth 0 {0,1,2} rows07
  else fifth 1 {1,2} rows16 ∨ fifth 1 {0,1,2} rows17

theorem rowsCover {e : ℕ} (p : e ≤ 1) (a : twoCases e) : remainingRows e := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · exact a.imp next06 next07
  exact a.imp next16 next17

universe u
theorem finiteRows {V : Type u} [Fintype V] [DecidableEq V] (G : Graph V)
    (reg : G.regular8) (lb : 16 ≤ Fintype.card V) (bad : ¬G.internal) :
    let n := Fintype.card V
    let H := numbered G (Fintype.equivFin V).symm
    17 ≤ n ∧ n ≤ 125 ∧ H.regular8 ∧ ¬H.packing ∧
      ((n ≤ 26 ∧ ∀ plan : OrderRows.Plans, OrderRows.checkOrder plan n = false) ∨
       (27 ≤ n ∧ (ParamGap H ∨ remainingRows (n%2)))) := by
  obtain ⟨l,h,r,b,s|⟨k,c|c⟩⟩ := finiteResidual G reg lb bad
  · exact ⟨l,h,r,b,.inl s⟩
  · exact ⟨l,h,r,b,.inr ⟨k,.inl c⟩⟩
  exact ⟨l,h,r,b,.inr ⟨k,.inr (rowsCover (by omega) c)⟩⟩
end BL.Uniform""")

if __name__=="__main__":
    generate()

