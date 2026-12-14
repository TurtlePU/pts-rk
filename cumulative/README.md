# Cumulative product ranks and sort axioms

[**When every sort inhabits every sort**](FULL.md) compares PTSrk, PTScrk and PTScrk⁺. Both extensions are conservative for closed inhabitation at ranks zero and one. Rank two already detects each extra sort axiom. The same costed normalizer succeeds in all three systems. [Sharp boundary](../theories/Cumulative/RankTest.v) · [Low ranks](../theories/Cumulative/Low.v) · [Full comparison](../theories/Cumulative/FullAudit.v)

## Cumulative products

PTScrk changes one relation in PTSrk. It is **strongly normalizing and consistent**, yet **strictly stronger even for inhabitation of closed types already well-formed in PTSrk**. Rocq checks all three statements on the original annotated de Bruijn syntax. The same β-reducer works for both calculi. The old single-result type inference algorithm needs a different interface. [Proofs](../theories/Cumulative/) · [Algorithms and complexity](ALGORITHMS.md) · [Executable checker](checker.py)

[Read the paper](PTS-crk.pdf) · [Markdown–TeX source](PTS-crk.tex). Theorem 3 in §5.2 classifies Church functions of every finite arity whenever no input rank exceeds the output rank.

## What can a Church numeral compute?

For ℕⱼ = Π(X : Uⱼ). (X → X) → X → X, Rocq checks the following results for all three systems. Representation means that one closed annotated term, applied to any tuple of ordinary Church numerals, is β-convertible to the corresponding output numeral.

| Numerical question | Answer |
|---|---|
| Which functions preserve rank in k arguments? | Choose a polynomial with natural coefficients independently for each of the 2ᵏ choices of which inputs are zero. For example, return y if x = 0 and xy otherwise. [Classification and example](../theories/Cumulative/ArityAudit.v) · [Construction](../theories/Cumulative/Many.v) |
| Which functions have type ℕⱼ → ℕⱼ? | Precisely the functions agreeing with a polynomial with natural coefficients at every positive input. The value at zero is arbitrary. [Original construction](../theories/Cumulative/ExactRank.v) · [All-sort upper bound](../theories/Cumulative/FullAudit.v) |
| What if the input ranks differ but none exceeds the output rank? | Discard all lower-rank arguments, then use the same classification. If every input has lower rank, only constants remain. [Independence and rank gain](../theories/Cumulative/ArityAudit.v) |
| What do parity and halving cost? | Each requires exactly one rank of descent. [Two explicit programs](../theories/Cumulative/TwoSlots.v) |
| Can binary length gain one rank? | It requires a strict drop. Its least sufficient drop is open here. [Literal statements](../theories/Cumulative/Audit.v) |

## The rule

Write Uᵢ for the paper’s sort of rank i. PTSrk and PTScrk have exactly the axioms Uᵢ : U₀. Given Γ ⊢ A : Uₐ and Γ,x:A ⊢ B : Uᵦ, PTScrk derives Γ ⊢ Πx:A.B : U𝚌 for **each** c ≥ max(a+1,b). The syntax, context rules, λ, application and β-conversion are the original ones. “Explicit” here means that a derivation chooses the result sort at product formation. The ordinary annotated term has no new constructor or rank field. In particular x:U₁ gives x : U₁ and U₁ : U₀. Neither judgment licenses an arbitrary increase. PTScrk⁺ adds Uᵢ : Uⱼ for all indices while retaining rigid variable declarations. Even the new sort axioms leave variable lookup unchanged. The lifting rule discussed after the model in the main paper would also raise the rank of a variable. [Rule and embedding](../theories/Cumulative/Rules.v) · [Paper, §6](../latex/PTS-rk.tex#L2112)

## A closed statement separating the two logics

Even the closed product P = U₀ → U₀ has a different spectrum. Its only original sort is U₁. In PTScrk its sorts are exactly U₁, U₂, … . This refutes reflection of individual typing judgments, but both U₁ and U₂ already have original inhabitants. To separate **provability**, we need a type for which *every* original proof is impossible.

Put W(X) = P → X. Consider the closed type

```text
C = Π F : (U₂ → U₀).
        (Π X : U₂. F (W(X))) → F (W(P)).
```

1. **C is an original statement.** In PTSrk both W(X), for X : U₂, and W(P) have rank two. For W(P), its domain P already forces that rank. Thus both calls of F are well-formed and C : U₂.
2. **PTScrk proves C.** The witness is λF.λh.h P, with the two domains shown in C as its annotations. The only extra choice it needs is P : U₂.
3. **PTSrk has no closed inhabitant of C.** Apply a supposed proof to fresh variables F and h of the displayed types. Weak-head normalize the resulting proof of F(W(P)). A sort, product or λ cannot have this neutral classifier. A neutral term in this context must start with F or h. The head F returns a sort after one argument. The only remaining possibility is h X with X : U₂. Its classifier forces F(W(X)) ≡β F(W(P)). Rigid-head injectivity gives W(X) ≡β W(P), and product injectivity gives X ≡β P. Original type stability would then identify U₂ and U₁. This also excludes longer application spines, since F(W(X)) cannot be a product.

The wrapping operation W is essential to this example. It lets the old language state the conclusion without already requiring P : U₂. The proof of emptiness uses original normalization and inversion; it does not appeal to a choice of model. [Closed separation theorem and witness](../theories/Cumulative/Separation.v) · [Head lemmas](../theories/Cumulative/Heads.v)

## Where conservativity holds

- **Low-rank closed statements.** If the weaker system already forms C at rank zero or one, the extension proves C exactly when the weaker system does. This covers dependent statements and permits a change of witness. [Both directions](../theories/Cumulative/Low.v)
- **Old derivations and computation.** Every original annotated typing derivation embeds with the same context, term and classifier. On the common syntax, one-step β-reduction and β-conversion are literally the same relations. In particular conversion of two old terms is reflected as well as preserved. [Embedding](../theories/Cumulative/Rules.v)
- **Principal formation.** For expressions built from sort literals, variables with a declared classifier convertible to a literal sort, and dependent products of these expressions, compute ranks by the original exact rule. At a product the answer is the *least* cumulative rank, and every larger one is possible. A variable has only its declared rank in both extensions. A sort literal has only rank zero in PTScrk and every rank in PTScrk⁺. This includes dependent examples such as ΠX:Uⱼ.X. [Exact spectrum theorem](../theories/Cumulative/Principal.v)
- **Simply typed implicational inhabitation.** There is also a normal-form argument for a logical fragment. Take distinct type parameters Xᵢ:U₀, form simple types from them using only nondependent arrows, and assume only term variables at such simple types. A cumulative β-normal inhabitant of a simple type is an ordinary simply typed inhabitant in the same context. At a λ, product injectivity identifies the normal annotation with the requested domain. At a neutral, each argument consumes the next domain of the simple type of its head variable. A type parameter has classifier U₀ and cannot supply such a proof head. These two observations give the result by induction on normal proof and neutral spine. With normalization this reflects *existence* of proofs; the original witness may be the normal form. One may close over the parameters by applying a proposed closed proof to fresh variables and abstracting again. The preceding three results have Rocq proofs. This fragment argument is given in prose.

## Audit of the main paper

The references follow the source headings and labels in the manuscript. “Checked” below means that the cumulative module was kernel-checked or the original theorem quantifies over the indicated PTS specification. The quantitative arguments and prototype are discussed separately. [Main paper](../latex/PTS-rk.tex) · [Coverage of the original formalization](../latex/ROCQ_REFERENCES.md)

| Paper result | PTScrk |
|---|---|
| Introduction, Girard’s System U | The result about System U stands. Its offending product closure does not occur here: every product output is strictly above the domain rank. The independent cumulative normalization proof settles this case. |
| §2, rewriting, β-equality and equality inversion | Same syntax, reduction under annotations, confluence, common-reduct characterization and product/sort injectivity. |
| §2, weakening, substitution and typing inversion | The original lemmas are generic in the two relations. Product generation gives an inequality for the witnessing ranks. |
| §2, functionality, totality, uniqueness and type stability | Totality holds. Functionality, uniqueness up to β, and the paper’s type-stability corollary fail. P itself at ranks 1 and 2 refutes both conclusions, even with identical subjects. |
| §2, correctness of types, context reduction and subject reduction | The original proofs apply. Regularity and subject reduction require totality and a well-formed context. A reduct retains each old typing and can acquire additional typings. |
| §§2–3, structural SN, atomic application, weak-head expansion, syntactic SN soundness | These concern the common reduction relation and carry over. The rank-indexed application/substitution proof needs a repair described below. |
| §3, strong normalization | **Checked for every cumulative typing in a well-formed context**, including reduction in annotations. [Normalization](../theories/Cumulative/Normalization.v) |
| §4, fixed-rank greedy normalization and its cost | The raw greedy pass, size estimates and cost per fixed number of rounds carry over directly. The [verified descent argument](../theories/Cumulative/Rounds.v) uses one admissible degree bound per redex head. The literal universal quantification over every possible chosen rank fails already on a one-step example. [Counterexample](../theories/Cumulative/Checking.v) · [Cost argument](ALGORITHMS.md#greedy-normalization-and-tower-complexity) |
| §4, closed conversion and type checking | Same TOWER lower bound. The [costed Rocq upper bound](../theories/Cumulative/FullAudit.v) covers closed normalization in all three calculi. The complexity of checking by symbolic inference is a mathematical argument. The paper’s displayed single-result synthesis rule and its original Agda estimator do not give this proof. |
| §5, polymorphic numerals, nonuniform ER representation, uniform unary ℰ² | Original terms and β equations embed unchanged. The displayed numeral family still has its old rank as its minimum. |
| §5, obstruction to uniform representation of all ER functions | The diagonal argument applies to fixed input/output types and elementary encodings using the fixed-degree bound. The degree of the entire fixed function type suffices. |
| §5, growth bound and exact ER characterization | The usual Church-numeral version survives. A complexity bound on the number *represented* requires a condition on output decoding. With arbitrary injective encodings there is a counterexample already in PTSrk. [Explanation](ALGORITHMS.md#which-numerical-functions) |
| §6, ZF+GCH model, emptiness of ΠX:Uⱼ.X | The existing mathematical model has nested code universes. Its rank-independent product code belongs to the minimum universe and hence to each larger one. All other semantic clauses use the same assignments. The supplied-hierarchy, classical and choice hypotheses of the repository model keep their original status. Separately, **emptiness at every j is checked syntactically**. [Canonicity](../theories/Cumulative/Canonicity.v) · [Model assumptions](../theories/ZFC_model/README.md) |
| §7, unary/order laws, finite separation, bounded cases, relational interpretation, graph interpretation of R | Every positive proof, ground refutation and deduction-preservation construction composes with the embedding. The nonfaithfulness example still works: its translated reflexivity statement has an original proof and its source underivability has the same arithmetic countermodel. The same transfer applies to the spelled-out constructor inversion proofs. |
| Conclusion, internal consistency | A PTSrk proof about the **original** checker remains a proof of that statement in PTScrk. Replacing the arithmetized checker by one for PTScrk changes the statement. The external normalization and emptiness proofs here do not construct that internal witness. |

## Why normalization survives

Choosing the least rank in the original proof at each occurrence is insufficient. Let S = (λX:U₁.X) P. It reduces in one step to P. The application S has only rank one, whereas its reduct P can also be given rank two. Transporting a chosen rank *backwards* across β-conversion would therefore be unsound. A second example is λx:U₀.P, whose classifiers differ even underneath a product binder. [Both spectra](../theories/Cumulative/Checking.v)

The repaired substitution induction records that a type **has a β-convertible representative** sorted at rank r. When the type is convertible to a product, confluence exposes a common product reduct. Subject reduction preserves the representative’s rank there. Product inversion supplies a domain at a rank strictly below r and a codomain at a rank at most r. The proof converts the argument to the exposed domain, then substitutes it into the exposed codomain. These are precisely the two inequalities needed by the mutual application/substitution induction. The proof works for every sort-axiom relation containing all Uᵢ : U₀. No step upgrades the rank of the β-expanded subject. [Rank representative lemma](../theories/Cumulative/RankView.v) · [Application and substitution induction](../theories/Cumulative/Normalization.v)

## Reproduce

Run the following from the repository root in the pinned Rocq environment. The first command is independent of Rocq and uses Python 3.10 or later. The second builds the pristine upstream kernel and the 30 cumulative modules in fresh directories, recursively checks both and compares their full assumption inventories. It prints the directory containing the logs. [Toolchain](../docs/DirectR-CI.md) · [Verification record](VERIFICATION.md)

```sh
python3 -B cumulative/test_checker.py
bash cumulative/check.sh
```

Rebuild the paper and verify its embedded source archive with `bash cumulative/build-paper.sh` from the repository root, using the [original manuscript’s TeX toolchain](../latex/README.md).
