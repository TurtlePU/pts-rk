\NeedsTeXFormat{LaTeX2e}
\ProvidesClass{pointfreepaper}[2026/11/29 Pointfree PTSrk literate paper]
\LoadClassWithOptions{article}
\hyphenation{pointfree}
\RequirePackage{fontspec,amsmath,amssymb,unicode-math,fvextra,xcolor}
\RequirePackage[backend=biber,style=alphabetic]{biblatex}
\edef\PointfreeBibliography{\directlua{tex.sprint(-2, assert(kpse.find_file("references.bib", "tex")))}}%
\expandafter\addbibresource\expandafter{\PointfreeBibliography}
\RequirePackage{hyperref,orcidlink,embedfile}
\RequirePackage{collapsedOverlay}
\newcommand{\RepositoryRoot}{..}
\newcommand{\LinkedWork}[1]{%
  \iffieldundef{file}
    {\iffieldundef{url}{#1}{\href{\thefield{url}}{#1}}}
    {\href{\RepositoryRoot/\thefield{file}}{#1}}}
\DeclareFieldFormat{title}{\mkbibemph{\LinkedWork{#1}}}
\DeclareFieldFormat[article,inproceedings]{title}{\mkbibquote{\LinkedWork{#1}}\isdot}
\DeclareFieldFormat{url}{}
\newcommand{\Scholar}[4]{#1\,\orcidlink{#2}\thanks{#4. \href{mailto:#3}{\nolinkurl{#3}}}}
\newcommand{\LabAuthor}[2]{#1\thanks{#2}}
\pdfstringdefDisableCommands{%
  \def\Scholar#1#2#3#4{#1 · https://orcid.org/#2 · #3 · #4}%
  \def\LabAuthor#1#2{#1 · #2}\def\and{\textLF{}}}
\DeclareSymbolFont{pointfreeams}{U}{msa}{m}{n}
\DeclareMathSymbol{\PointfreeRewrite}{\mathrel}{pointfreeams}{"20}
\pdfvariable gentounicode=1
\pdfextension glyphtounicode {squiggleright}{21DD}
\ExplSyntaxOn
\cs_new_protected:Npn \PointfreeAuthorMetadata {
  \tl_set:No \l_tmpa_tl {\@author}
  \tl_replace_all:Nnn \l_tmpa_tl { ~ \and } { \and }
  \hypersetup{pdfauthor={\l_tmpa_tl}}
}
\ExplSyntaxOff
\newcommand{\PointfreeAttachments}{%
  \embedfile[mimetype=text/plain,desc={Literate Kotlin manuscript}]{typechecker.lkt}%
  \embedfile[filespec=typechecker.kt,mimetype=text/plain,desc={Extracted Kotlin checker, catalogue and tests}]{etc/typechecker.kt}%
  \embedfile[filespec=helpers.kt,mimetype=text/plain,desc={Kotlin platform helpers}]{etc/helpers.kt}%
  \embedfile[mimetype=text/plain,desc={AI-optimized aligned WebAssembly translation}]{typechecker.wat}}
\AtBeginDocument{%
  \let\rightsquigarrow\PointfreeRewrite
  \PointfreeAuthorMetadata
  \hypersetup{pdfsubject={A bidirectional pointfree checker with four telescopes and 49 rank-indexed schemes}}%
  \PointfreeAttachments
  \RecustomVerbatimEnvironment{Verbatim}{Verbatim}{fontsize=\footnotesize,numbers=none,
    breaklines=true,breakanywhere=true,breaksymbolleft={},listparameters={\setlength{\topsep}{3pt}}}}
\setlength{\emergencystretch}{2em}
