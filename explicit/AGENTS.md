# Working on Explicit PTS-rk

This is the Explicit PTS-rk research note in the Tav-Systems project. Read [HANDOFF.md](HANDOFF.md) for the mathematical context and open ends. Follow the user's current task. The research suggestions in the handoff are optional.

## Changes to the paper

- Edit the top-level `Explicit-PTS-rk.tex` in UTF-8. It uses LaTeX.md with a structured header, Markdown headings, fenced theorem environments, Unicode mathematics and smartHybrid commands. The file under `_build/` is generated.
- Preserve the authors, affiliations, identifiers and exact disclosure in the source unless the user asks for changes. Preserve the cursive universe notation 𝒰ᵢ. Use `%citet{key}` or `%citep{key}` with entries in `bibliography.bib`.
- Keep the abstract focused on the internal consistency motivation, Geuvers and collaborators, the MetaMath Zero comparison, and interaction nets on serial binary streams. Array algorithms and tree certificates are discussed in the body.
- If a bound changes, reconcile its size parameters and assumptions across the abstract, theorem, proof, examples and Section 7. Distinguish parallel rounds, total interactions and physical signal travel.
- Run `make verify` for changes to the paper or algorithms. The main PDF is regenerated. Check the pages affected by edits. With Python alone, `make test` exercises the examples. State which checks actually ran.

## Changes to the algorithms

Use [check_examples.py](check_examples.py) for existing reference operations and deterministic tests. Add a small counterexample when fixing a failure. Tests provide evidence for specific routines. Identify any new assumptions or unproved steps separately, especially when moving from word operations to local net rules.
