(** Align the caller's two independent typings with the physical judgment.
    The child visit spends its own comparison digit, in the same receivers. *)
From Stdlib Require Import Arith.PeanoNat List Lia.
From ManuscriptAnnotatedHandlers Require Slot.
From ManuscriptAnnotatedEquality Require Fold Query Clock Client.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFinalConv Require Evidence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticSourceJudgmentFields
 ArithmeticTermTowerBounds ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Record site G (e v:env)c d C s r:Type:=Site {
 decoded:derives G(fact(t e 1)(Succ(t e 0))Natural[d;v 5]);
 cap:le G c(t e 8); mark:derives G(Clock.mark(t e)c(v 16));
 raw_room:le G(v 16)(e 3); six_room:le G(v 16)(e 5);
 left:Agreement.occurrence G(t e)(e 2)d C s(v 6);
 right:Agreement.occurrence G(t e)(e 2)d C r(v 7)
}.
Lemma align G e tags d C s d' C' s' A (D:derives G(Eq d' d))(K:derives G(Eq C' C))(S:derives G(Eq s' s))
 (occ:Agreement.occurrence G e tags d C s A):Agreement.occurrence G e tags d' C' s' A.
Proof.
 destruct occ as [p T l h row tag dim cost]. econstructor;[|exact tag|exact dim|exact cost].
 eapply two_equal;[apply eq_reflexivity| |exact row]. apply ArithmeticTypedSourceApplicationRules.tj_equal;
 first[apply symmetry;assumption|apply eq_reflexivity].
Qed.
Definition from_query G e v c d C s r T (ask:derives G(Query.inputs e c(ej d C s r T)v)):site G e v c d C s r.
Proof.
 destruct(ArithmeticSourceJudgmentFields.ej_fields _ _ _ _ _ _ _ _ _ _ _(and_left _ _ _ ask))as [D [K [S [R _]]]].
 pose(rest:=and_right _ _ _ ask). pose(num:=and_left _ _ _ rest). pose(bounds:=and_right _ _ _ rest).
 pose(bank:=and_right _ _ _(and_right _ _ _ bounds)). pose(rows:=and_right _ _ _(and_right _ _ _ bank)).
 constructor.
 - exact(two_equal _ _ _ _ _ _ _ _ (symmetry _ _ _ D)(eq_reflexivity _ _)num).
 - exact(and_left _ _ _ bounds).
 - exact(and_left _ _ _(and_right _ _ _ bounds)).
 - exact(and_left _ _ _ bank).
 - exact(and_left _ _ _(and_right _ _ _ bank)).
 - apply(align _ _ _ _ _ _ _ _ _ _ D K S). exact(Slot.occurrence _ _ _ _ _ _ _ _ _ _(and_left _ _ _ rows)).
 - apply(align _ _ _ _ _ _ _ _ _ _ D K R). exact(Slot.occurrence _ _ _ _ _ _ _ _ _ _(and_right _ _ _ rows)).
Defined.
Theorem child G e c p d C s r T n A B z k Z (fee:k<=2^14)(w:Fold.world G e)
 (row:derives G(tr e p(ej d C s r T)))(known:derives G(Query.task e p(ej d C s r T)))
 (strict:le G(Succ p)c)(cap0:le G c(t e 8))(at_c:derives G(Clock.mark(t e)c z))
 (rw:le G z(e 3))(sw:le G z(e 5))(num:derives G(fact(t e 1)(Succ(t e 0))Natural[d;n]))
 (L:Agreement.occurrence G(t e)(e 2)d C s A)(R:Agreement.occurrence G(t e)(e 2)d C r B)
 (use:forall J f,mv G J f->forall y,le J(it k(rn f(t e 0)))y->le J(it k y)(rn f z)->
   derives J(Evidence.packet(rn f(e 5))(rn f(e 6))y(rn f n)(rn f A)(rn f B))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Clock.child G(t e)c p k z Z fee(Agreement.entry _ _ _(Fold.trace _ _ w))cap0 strict at_c).
 intros J f m y stage base room. apply(use J f m y base room).
 pose proof(Slot.tree_ren _ _ _ _ _ _ m row)as tree;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tree.
 pose proof(m _ known)as ih;rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename in ih.
 pose proof(m _ num)as dn;rewrite fact_rename in dn.
 pose(cost:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing k J y)room).
 eapply(Client.at_stage J(act f e)(rn f p)(rn f d)(rn f C)(rn f s)(rn f r)(rn f T)(rn f n)(rn f A)(rn f B)y tree dn).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m L).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m R).
 - exact(m _ (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)cap0)).
 - exact stage.
 - exact(transitive _ _ _ _ cost(m _ rw)).
 - exact(transitive _ _ _ _ cost(m _ sw)).
 - exact ih.
Qed.
Print Assumptions child.
