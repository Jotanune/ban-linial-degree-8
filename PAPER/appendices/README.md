# Rebuilding the English documents

The credited author of all three documents is Javier Núñez Gallego-Albertos.

The article and the two-page guide are written directly in LaTeX. The full English supplement uses `PAPER/supplement.md` as its editable source. The supplied `supplement.tex` can also be compiled directly. The generator checks the order of the sections and supplies the byline and PDF metadata.

Starting at the distribution root, use Python 3.11 or later and Tectonic 0.15.0.

```sh
python3 -B PAPER/appendices/assemble.py
cd PAPER
tectonic main.tex
tectonic supplement.tex
tectonic summary.tex
```

On first use, Tectonic may need to download TeX resources. With a populated cache the reference build used `tectonic -C -k --keep-logs` for each source. The supplied PDFs have 16, 41 and 2 pages respectively. The PDFs may differ at the byte level after regeneration. Run these commands in a working copy to preserve the delivered hashes.

The supplement follows the shortened mathematical argument A61, including the amended P11. The two Lean proofs and their shared seven certificates are described in the article. The historical audits and the P11 correction are recorded separately.
