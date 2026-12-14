(** Equality conversion leaves the two subjects in place. Query the actual
    first child with the parent's occurrences and retain its signed witness. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require Slot Select.
From ManuscriptAnnotatedEquality Require Fold Query Client.
From ManuscriptFinalConv Require Evidence.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Lemma at_child G e c p d C s r X Y (world:Fold.world G e)(strict:derives G(Le(Succ p)c))
 (tree:derives G(tr e p(ej d C s r X)))(ih:derives G(Query.task e p(ej d C s r X))):
 derives G(Query.task e c(ej d C s r Y)).
Proof.
 apply Query.put;intros J f m v fit req;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in req.
 destruct(Select.from_query _ _ _ _ _ _ _ _ _ req)as [num cap mark rw sw L R].
 pose proof(Slot.tree_ren _ _ _ _ _ _ m tree)as row;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in row.
 pose proof(m _ ih)as task;rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename in task.
 eapply(Select.child J(act f e)(rn f c)(rn f p)(rn f d)(rn f C)(rn f s)(rn f r)(rn f X)(v 5)(v 6)(v 7)
  (v 16)0 _ ltac:(lia)(Fold.move _ _ _ _ m world)row task(m _ strict)cap mark rw sw num L R).
 intros I g u z base room packet;unfold Query.output;rewrite Evidence.moved.
 eapply Client.widen;[exact packet|exact room].
Qed.
Theorem rule15:Fold.branch RuleGraph.conversion_eq.
Proof.
 intros G e c a cs w past root ls guard tests.
 eapply(Slot.open_child G e c _ _ cs _ 0 _ w past root ls ltac:(change(0<2);lia)).
 intros J f m p strict row ih.
 change(derives J(tr(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in row.
 change(derives J(Query.task(act f e)p(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 6)))))in ih.
 change(derives J(rename_formula f(Query.task e c(ej(a 0)(a 1)(a 4)(a 5)(a 7))))).
 rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in row,ih.
 exact(at_child _ _ _ _ _ _ _ _ _ _(Fold.move _ _ _ _ m w)strict row ih).
Qed.
Print Assumptions rule15.
