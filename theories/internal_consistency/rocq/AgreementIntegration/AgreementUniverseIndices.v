(** Symbolic sort indices from the actual erase_sort Code clauses and any
    signed equality of their universe tuples. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticEquality ArithmeticTreeDeductions ArithmeticCallArguments ArithmeticModelCarrier ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticNaturalFunctionality ArithmeticLogicalDeductions ArithmeticDigitBounds ArithmeticOrderDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require Import AgreementUniverseSelector AgreementProductView AgreementChurchSelector AgreementSelectorTails AgreementSelectorBeta
 AgreementProjectedRows AgreementProjectedRanks AgreementSymbolicProjection AgreementRebase AgreementSelectorPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sel1:=(AgreementChurchSelector.selector first_grade).
Definition eval G p n a i (h:supply G p)(lim:derives G(Le n(p 0)))(digit:derives G(fact(p 3)(Succ(p 2))Natural[a;i])):
 paid G(p 9)(p 10)(p 6)11 Tree n(ap(universe a)sel1)(sort a).
Proof.
 eapply(AgreementUniverseSelector.projected G(p 4)(p 5)(p 6)(p 7)(p 9)(p 10)(Add(p 0)(p 2))n a i
 (small _ _ h)(large _ _ h)(compared _ _ h)(include_large _ _ h)(substitution _ _ h)(evaluation _ _ h)).
 - intros [|[|k]];[eapply transitive;[exact lim|apply ArithmeticAdditionCancellation.extend_right]|
   eapply transitive;[exact(field _ _ _ _ _ 0 digit)|apply ArithmeticDigitBounds.extend_left]|destruct k;apply zero].
 - exact(allocate _ _ h).
 - exact(digits _ _ h).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (include_small _ _ h)(original _ _ h)(small _ _ h)digit).
Qed.
Theorem separated G p n e a b i j (h:supply G p)
 (E:derives G(signed(p 0)(p 1)n e(universe a)(universe b)))
 (A:derives G(fact(p 3)(Succ(p 2))Natural[a;plus3 i]))(B:derives G(fact(p 3)(Succ(p 2))Natural[b;plus3 j])):derives G(Eq i j).
Proof.
 pose(le:=transitive _ _ _ _ (include_small _ _ h)(include_large _ _ h)).
 pose(copy:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (original _ _ h)(large _ _ h)le (source _ _ h)(lifted _ _ h)(reflexive _ _)E).
 pose(lim:=field _ _ _ _ _ 0 E).
 pose(left:=eval _ _ _ _ _ h lim A);pose(right:=eval _ _ _ _ _ h lim B).
 assert(sc:derives G(fact(p 5)(Succ(p 4))Scope[n;sel1])).
 { eapply(AgreementUniverseSelector.selector_scope G(p 4)(p 5)(Add(p 0)(p 2))n a (small _ _ h)).
   - intros [|[|k]];[eapply transitive;[exact lim|apply ArithmeticAdditionCancellation.extend_right]|
     eapply transitive;[exact(field _ _ _ _ _ 0 A)|apply ArithmeticDigitBounds.extend_left]|destruct k;apply zero].
   - exact(allocate _ _ h).
   - exact(digits _ _ h). }
 pose(path:=selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (lifted _ _ h)(compared _ _ h)(final _ _ h)(large _ _ h)(included _ _ h)
 (original_room _ _ h first_grade)(application_room _ _ h first_grade)(join_room _ _ h)copy
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (include_large _ _ h)(small _ _ h)(large _ _ h)sc)left right).
 exact(ranks _ _ _ _ _ _ _ _ _ _ (large _ _ h)(final _ _ h)
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ le(original _ _ h)(large _ _ h)A)
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ le(original _ _ h)(large _ _ h)B)path).
Qed.
Lemma universe_ren a f:rn f(universe a)=universe(rn f a).
Proof. exact(raw_ren esort (fun _=>a) f). Qed.
Definition open_sort G p n a L Z (h:supply G p)(P:derives G(erases(p 0)(p 1)n(sort a)L))
 (use:forall J f,moves G J f->forall i hi,
 derives J(fact(rn f(p 3))(Succ(rn f(p 2)))Natural[rn f a;i])->
 derives J(fact(rn f(p 3))(Succ(rn f(p 2)))Natural[hi;plus3 i])->
 derives J(Eq(universe hi)(rn f L))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(inspect_shape _ _ _ _ _ _ esort (fun _=>a) _ _ (source _ _ h)P).
 intros J f v mv d root out [C O]. apply(use J f mv (v 2)(v 3));[|exact(O 1 _ _ eq_refl)|exact out].
 eapply two_equal;[exact(ArithmeticTreeDeductions.unary_injective _ _ _ _ root)|apply eq_reflexivity|exact(O 0 _ _ eq_refl)].
Qed.
Theorem sort_indices G p n a b L U e (h:supply G p)(P:derives G(erases(p 0)(p 1)n(sort a)L))
 (Q:derives G(erases(p 0)(p 1)n(sort b)U))(E:derives G(signed(p 0)(p 1)n e L U)):derives G(Eq a b).
Proof.
 eapply(open_sort _ _ _ _ _ _ h P);intros J f mv i x ia xa xl.
 pose(h1:=move _ _ _ _ mv h);pose proof(mv _ Q)as d;rewrite erases_ren,sort_ren in d.
 pose proof(mv _ E)as edge;rewrite signed_ren in edge.
 eapply(open_sort _ _ _ _ _ _ h1 d);intros K g mg j y jb yb yu.
 pose(h2:=move _ _ _ _ mg h1).
 pose proof(mg _ edge)as path;rewrite signed_ren in path.
 pose proof(mg _ ia)as ia';pose proof(mg _ xa)as xa';rewrite fact_rename in ia',xa'.
 pose proof(mg _ xl)as xl';cbn [rename_formula] in xl';rewrite universe_ren in xl'.
 pose(iq:=separated K (acted g(acted f p))(rn g(rn f n))(rn g(rn f e))(rn g x)y(rn g i)j h2).
 eapply(same_code _ _ _ _ _ _ _ (original _ _ h2)ia' jb);apply iq;[|exact xa'|exact yb].
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|
 apply ArithmeticEquality.symmetry;exact xl'|apply ArithmeticEquality.symmetry;exact yu|exact path].
Qed.
Print Assumptions separated.
Print Assumptions sort_indices.
