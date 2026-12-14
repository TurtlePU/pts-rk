# When every sort inhabits every sort

Call the new calculus **PTScrk⁺**. The first closed statements to acquire proofs have **rank two**. At ranks zero and one it is conservative for closed inhabitation. This holds even if the weaker system is the original PTSrk. The same normalizer, with its original cost bounds, works for all three calculi.

[Proofs and formal statements](../theories/Cumulative/FullAudit.v) · [Paper](PTS-crk.pdf) · [Executable study](checker.py) · [Verification](VERIFICATION.md)

## Three specifications on one syntax

Write a and b for the sort indices assigned to the domain and codomain of a dependent product, and c for its result index.

| System | Uᵢ : Uⱼ when | Product rule |
|---|---|---|
| PTSrk | j = 0 | c = max(a+1,b) |
| PTScrk | j = 0 | c ≥ max(a+1,b) |
| PTScrk⁺ | always | c ≥ max(a+1,b) |

Every derivation carries over from each row to the next, with all annotations intact. **The new axiom applies to sort literals.** In context X:U₀ the variable X still has just U₀ up to β. There is no general rule taking t:Uᵢ to t:Uᵢ₊₁. In particular (λX:U₀.X) U₇ has only sort U₀ although its reduct U₇ has every sort. This also distinguishes the proposal from the separate lifting rule mentioned at the end of [§6 of the main paper](../latex/PTS-rk.tex#L2112). [Specifications](../theories/Cumulative/Rules.v) · [Formal application counterexample](../theories/Cumulative/FullAudit.v)

## A sharp boundary for conservativity

Here the rank of a statement C is a **formation** index in the weaker calculus, so C : Uₖ. Inhabitation means ∃t. ∅ ⊢ t : C. The proof t may change. For instance, PTScrk⁺ proves U₁ using U₀, while PTSrk proves U₁ using U₀ → U₀. Even though U₁ : U₀ in both, the first witness fails in PTSrk and PTScrk.

### All closed statements at rank zero or one

Let S be PTSrk or PTScrk. For every closed C with ∅ ⊢ₛ C : Uₖ and k ≤ 1,

> ∅ ⊢₊ t : C for some t  ⇔  ∅ ⊢ₛ v : C for some v.

The argument applies to arbitrary annotated C, including ones with redexes. Reduce C at the head. Every product encountered has a domain of rank zero and a codomain of rank at most one. Apply a proposed proof to a fresh variable and continue with the codomain. All declarations introduced this way have types formed at rank zero. None of those types can be convertible to a product. A common reduct would be a product at rank zero, violating the domain inequality.

In such a context no neutral application can be typed. If the remaining goal is a variable, a weak-head normal proof must be a variable whose declaration is convertible to that goal. The same lookup and conversion work in S. If the goal is a literal sort, S already has an inhabitant. Use D₀ = U₀ and Dᵣ₊₁ = Dᵣ → U₀, so Dᵣ : Uᵣ even in PTSrk. Abstract the fresh variables and convert back to the original goal. [Rocq proof of both reflections](../theories/Cumulative/Low.v)

### Rank two detects each added axiom

The smallest example takes W(X) = U₀ → X and

```text
C = Π F : (U₁ → U₀).
      (Π X : U₁. F (W(X))) → F (W(U₀)).
```

Even PTSrk forms C : U₂. Both W(X) and W(U₀) have rank one because their common domain U₀ has rank zero. The annotated proof in PTScrk⁺ is

```text
λ F : (U₁ → U₀). λ h : (Π X : U₁. F (W(X))). h U₀
```

It uses U₀ : U₁. Why can PTScrk find no other proof? Apply any purported proof to fresh F and h, and weak-head normalize. The goal F(W(U₀)) forces a variable head. The head F would return a sort and cannot take a second argument. The only possible form is h X for some X : U₁. Injectivity at the head F, then at the product W, forces X ≡β U₀. Since U₀ is normal, X reduces to U₀. Subject reduction now requires precisely the missing judgment U₀ : U₁. No uniqueness of typing is needed.

In fact fix any j = r+1. Replace U₁ by Uⱼ in the two binder domains, W by Wᵣ(X) = Dᵣ → X, and the final argument U₀ by Uᵢ. The resulting Cᵢᵣ still has original rank two. For **any** relation A on sort indices containing all pairs (i,0), together with cumulative product formation,

> Cᵢᵣ is inhabited  ⇔  A(i,r+1).

The same proof uses h Uᵢ in the forward construction and recovers the actual literal axiom in the converse. Hence inclusion of provable original rank-two statements between two such calculi is equivalent to inclusion of their entire sort-axiom relations. [RankTest.Detect and RankTest.Compare](../theories/Cumulative/RankTest.v)

## Main paper, result by result

These are the [source sections of PTS-rk](../latex/PTS-rk.tex). The [earlier comparison](README.md#audit-of-the-main-paper) details PTScrk.

| Source result | Effect of allowing all sort axioms |
|---|---|
| Introduction, System U | The obstruction to the problematic closure remains. A product never lives at or below its chosen domain rank. In particular no product can have rank zero. |
| [§2, β theory](../latex/PTS-rk.tex#L329) | Same reduction under annotations, confluence, common reducts, and inversion at sorts and products. Conversion is preserved and reflected on the entire shared syntax. |
| [§2, typing](../latex/PTS-rk.tex#L465) | Weakening, substitution, inversion, totality, correctness of types, context reduction and subject reduction apply. The last three use their usual well-formedness hypotheses. |
| [§2, functionality and stability](../latex/PTS-rk.tex#L548) | Both relations are now nonfunctional. Uniqueness up to β and type stability fail even on U₀ itself, with classifiers U₀ and U₁. Variable rigidity and uniqueness of a function's first domain up to β survive. |
| [§§2–3, normalization](../latex/PTS-rk.tex#L761) | Structural lemmas, atomic application, weak-head expansion and syntactic normalization soundness are unchanged. In the mutual application and substitution proof, keep a β-convertible representative of the type at the required rank. This proves strong normalization for every sort relation containing the ground axioms. [Proof](../theories/Cumulative/Normalization.v) |
| [§4, bounded and automatic normalization](../latex/PTS-rk.tex#L1289) | Same greedy pass, corrected rank scan and costed automatic normalizer. Use existence of a small admissible degree for each head. [Fixed degree](../theories/Cumulative/Rounds.v) · [Closed bound](../theories/Cumulative/Scan.v) |
| [§4, decision problems](../latex/PTS-rk.tex#L1372) | Closed typed β-convertibility and closed annotated type checking remain TOWER-complete under elementary reductions. The checker needs symbolic synthesis. The lower bound imports [Nguyễn’s simply typed result](https://arxiv.org/html/2305.12601v4) through the [Church-style embedding](../theories/NormalizationComplexity/STLCEmbedding.v). |
| [§5, computation](../latex/PTS-rk.tex#L1572) | The original numeral programs, nonuniform elementary construction and uniform ℰ² construction transfer. The fixed-type diagonal obstruction remains. Ordinary Church readback gives the elementary upper bound. The qualification on arbitrary injective codes still applies. [Encoding issue](ALGORITHMS.md#which-numerical-functions) |
| [§6, semantics](../latex/PTS-rk.tex#L2016) | Every code universe in the displayed model already contains **every** sort code. Product codes are chosen independently of the rank and the universes are nested. The same set-theoretic hypotheses suffice for this mathematical argument. The separate syntactic proof that ΠX:Uⱼ.X is empty for every j uses no model. [Emptiness](../theories/Cumulative/Canonicity.v) |
| [§7, arithmetic](../latex/PTS-rk.tex#L2134) | The unary domain, order laws, finite separation, bounded cases, relational and graph interpretations and their deduction translations all embed. The mutual interpretability of the two arithmetic theories is independent of the target calculus. The counterexample to faithfulness persists because the target proof embeds and the arithmetic countermodel is unchanged. |
| [Conclusion](../latex/PTS-rk.tex#L2680) | The published internal proof still proves its statement about the original checker. Internal consistency of either revised calculus would require changing the encoded judgment and proving the new statement. |

## Algorithms and numerical functions

The symbolic PTScrk checker needs **one change** to its inference rules. On a sort literal synthesize every Uⱼ with j ≥ 0. Keep variable declarations rigid. More generally, each typable subject has either one classifier up to β or a fixed dependent product telescope ending in Uⱼ for all j ≥ m. The entire ambiguity is one natural number. The new [classifier theorem](../theories/Cumulative/Spectrum.v) checks the two alternatives for both cumulative calculi, including substitution through the remaining telescope at application. The executable study uses `checks(t, T, all_sorts=True)`. The original PTSrk checker would additionally need the upward rule for products.

The same scan and normalization budgets are checked for the original executable functions. In the repository’s tree-cost model, for size s in the unary encoding, the scan costs at most 7s and the closed automatic normalizer costs at most tower(4s+3,18s+8), including the scan. The mathematical TOWER argument for the complete typing algorithm and the quadratic time, linear space design for checking supplied explicit derivations are separate from these Rocq cost proofs. [Proof and algorithm details](ALGORITHMS.md) · [All public bounds](../theories/Cumulative/FullAudit.v)

For any finite number of Church inputs, if every input rank is at most the output rank j, all three systems represent exactly the same functions. Arguments below rank j have no effect, even on the choice of branch. For the remaining arguments, fix which are zero and choose a polynomial in the others with natural coefficients. These choices are independent. In particular a unary function at equal ranks agrees with a polynomial on all positive inputs and has an arbitrary value at zero. Parity and halving still require exactly one rank of descent. Binary length needs a strict drop. Its least sufficient drop and equality of the three numerical classes for every fixed decreasing pair of ranks are left open. [Formal numerical comparison](../theories/Cumulative/ArityAudit.v)

To reproduce the study run `python3 -B cumulative/test_checker.py` and, with the [pinned tools](../docs/DirectR-CI.md), `bash cumulative/check.sh` at the repository root. No production certificate format changes are needed.
