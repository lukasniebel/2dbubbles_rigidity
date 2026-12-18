# Reading the blueprint locally

The five chapters in [src/chapters](src/chapters) share the front matter in
[src/content.tex](src/content.tex). Run these commands at the repository root
with Lean Blueprint, Graphviz and a TeX installation including XeLaTeX and
latexmk.

~~~sh
leanblueprint pdf
leanblueprint web
leanblueprint serve
~~~

For the PDF alone, run the following with XeLaTeX and latexmk.

~~~sh
(cd blueprint/src && latexmk)
~~~

The text and dependency graph are independent of doc-gen4. To use the
optional declaration links, place a local doc-gen4 site in `blueprint/docs/`
and serve the parent directory with
`python3 -m http.server --bind 127.0.0.1 --directory blueprint`. Open
`/web/` on that server so the links can reach the sibling `/docs/` site.

The web renderer rewrites `blueprint/lean_decls` in reading order. Restore
its canonical order and verify the declarations against the built library
from the repository root.

~~~sh
python3 scripts/blueprint-decls.py > blueprint/lean_decls
lake exe checkdecls blueprint/lean_decls
~~~
