# Citation style

`ieee.csl` is the unmodified IEEE citation style from the
[Citation Style Language styles repository](https://github.com/citation-style-language/styles/blob/master/ieee.csl).
Its embedded contributor credits and Creative Commons Attribution-ShareAlike
3.0 license notice are retained. It is used only to format the bibliography.
The exact downloaded file is identified by the SHA-256 in `paper-build.json`.

`build_paper.py` converts the canonical manuscript's numeric reference labels
to the corresponding keys in `REFERENCES.bib`, then generates the typeset PDF
and its matching Markdown and LaTeX sources. Typesetting may renumber references
by first appearance; every citation still identifies the same source.
