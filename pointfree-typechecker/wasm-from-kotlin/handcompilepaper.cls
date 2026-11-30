\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{handcompilepaper}[2026/11/30 Pointfree Kotlin to WebAssembly]
\LoadClassWithOptions{pointfreepaper}
\renewcommand{\PointfreeAttachments}{%
  \embedfile[mimetype=text/plain,desc={Bilingual literate manuscript}]{HandCompile.lkt}%
  \embedfile[mimetype=text/plain,desc={Complete WebAssembly text extracted from the listings}]{pointfree.wat}}
