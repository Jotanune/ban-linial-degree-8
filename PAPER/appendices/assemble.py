"""Build the English supplement TeX from the local Markdown master, Python 3."""
import re
from pathlib import Path
base = Path(__file__).resolve().parents[1]
src = (base/'supplement.md').read_text(encoding='utf-8-sig')
pre = r"""\documentclass[11pt,a4paper]{article}
\usepackage[margin=26mm,headheight=14pt]{geometry}
\usepackage{amsmath,amssymb}
\usepackage[hidelinks]{hyperref}
\hypersetup{pdftitle={Internal Partitions of 8-Regular Graphs. Mathematical Supplement},pdfsubject={Structural reductions and finite verification for the degree-eight case},
  pdfkeywords={regular graphs, internal partitions, Ban-Linial, Lean 4},
  pdfauthor={Javier Núñez Gallego-Albertos}}
\newcommand{\file}[1]{\texttt{\detokenize{#1}}}
\setlength{\emergencystretch}{3em}
\setlength{\parskip}{2.5pt plus 0.6pt}
\setlength{\parindent}{1.2em}
\widowpenalty=9000
\clubpenalty=9000
\setcounter{tocdepth}{1}
\setcounter{secnumdepth}{0}
\renewcommand{\contentsname}{Contents}
\pagestyle{myheadings}
\markboth{Internal Partitions of 8-Regular Graphs}{Mathematical supplement}
\begin{document}
\begin{center}
{\LARGE\bfseries Internal Partitions of 8-Regular Graphs\par}
\vspace{6pt}
{\large Mathematical supplement to the computer-assisted proof\par}
\vspace{4pt}
{\normalsize Javier Núñez Gallego-Albertos\par}
\end{center}
"""
# Reflow wide displays without altering their content.
src=src.replace(r' A=H\setminus K,\quad B=X,\quad |A|=a=c-2,\quad |B|=b=a+g,\quad',r' \begin{gathered}A=H\setminus K,\quad B=X,\quad |A|=a=c-2,\quad |B|=b=a+g,\\')
src=src.replace(r'g=n+1-2c,\qquad q=a+7+s,\quad s\ge g.',r'g=n+1-2c,\qquad q=a+7+s,\quad s\ge g.\end{gathered}')
src=src.replace('42\\le f\\le46\\qquad\\text{or}\\qquad',r'\begin{gathered}42\le f\le46\qquad\text{or}\\')
src=src.replace(r'(14,2,0)\}.',r'(14,2,0)\}.\end{gathered}')
src=src.replace(r'a\le\max_{i+j\le8-h}\left(10+L(i)+R(j)-h-',r'\begin{aligned}a&\le\max_{i+j\le8-h}\big(10+L(i)+R(j)-h\\ &\qquad-')
src=src.replace(r'L(i)+i-R(j)-j-3)\right).',r'L(i)+i-R(j)-j-3)\big).\end{aligned}')
src=src.replace(r'E(l,r,\rho)&=\max_z\left[\min(z+14,',r'E(l,r,\rho)&=\max_z\bigg[\min(z+14,')
src=src.replace(r'(z-5)_+ r/(1+r)\rfloor)',r'(z-5)_+ r/(1+r)\rfloor)\\ &\qquad')
src=src.replace(r'\end{cases}\right]\quad(r>0).',r'\end{cases}\bigg]\quad(r>0).')
lines = [pre]
def prose(s):
    s=re.sub(r'([A-Za-z_][A-Za-z_0-9/]*\.(?:py|log|lean|md|zip|cpp))\b',r'\\file{\1}',s)
    s=re.sub(r'\*\*(.*?)\*\*',r'\\textbf{\1}',s)
    return s.replace('–','--').replace('’',"'")
def heading(s):
    return re.sub(r'\\\((.*?)\\\)',lambda m:r'\texorpdfstring{'+m[0]+'}{'+m[1]+'}',prose(s))
flags=[]
state=None
row=0
author = "Javier Núñez Gallego-Albertos"
assert src.splitlines()[3] == "**Author:** "+author
assert ("pdfauthor={"+author+"}") in pre
for ln in src.splitlines()[4:]:
    if state=="code":
        if ln.startswith('~~~'):
            lines.append(r'\end{verbatim}\endgroup')
            state=None
        else: lines.append(ln)
    elif state=="display":
        lines.append(ln)
        if ln==r'\]':state=None
    elif ln.startswith('|'):
        cells=[c.strip() for c in ln.strip('|').split('|')]
        if state!='table':
            lines.append(r'\begin{center}\small\begin{tabular}{l'+'r'*(len(cells)-1)+r'}\hline')
            row=0
            state='table'
        if ln.startswith('|-'):lines.append(r'\hline')
        else:
            lines.append(' & '.join(prose(c) for c in cells)+r'\\')
            row+=1
    elif state=='table':
        assert not ln
        lines.append(r'\hline\end{tabular}\end{center}')
        state=None
    elif ln.startswith('~~~'):
        lines.append(r'\begingroup\footnotesize\begin{verbatim}')
        state='code'
    elif ln==r'\[':
        if not lines[-1]:lines.pop()
        lines.append(ln)
        state="display"
    elif ln.startswith('## '):
        key=ln[3:].split('.')[0]
        if key=='P1':
            lines.append(r'\clearpage\begingroup\small\setlength{\parskip}{0pt}\tableofcontents\endgroup\clearpage')
        if key in ['P11','P25','P36']:
            lines.append(r'\clearpage')
        flags.append(key)
        lines.append(r'\section{'+heading(ln[3:])+'}')
    elif ln.startswith('### '):
        lines.append(r'\subsection{'+heading(ln[4:])+'}')
    elif ln.startswith('* '):
        lines.append(r'\par\noindent\hangindent=1.3em\makebox[1.3em][l]{\(\bullet\)}'+prose(ln[2:]))
    elif re.match(r'\d\. ',ln):
        lines.append(r'\par\noindent\hangindent=1.3em\makebox[1.3em][l]{\textbf{'+ln[:2]+'}}'+prose(ln[3:]))
    elif not ln and lines[-1]==r'\]':
        continue
    else:lines.append(prose(ln))
assert state is None
assert flags==['P'+str(i) for i in [1,2,3,5,6,7,8,9,10,11,12,15,16,19,20,21,22,23,24,25,27,28,29,32,36,37,38,39,40]]+['H97']
assert 'P14' not in src
lines.append(r'\end{document}')
out='\n'.join(lines)+'\n'
(base/'supplement.tex').write_text(out,encoding='utf-8',newline='\n')
print(f"{len(flags)} sections, {len(out)} characters")