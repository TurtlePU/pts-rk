(** A stage digit funds both model codes. The allowance inside MeasuredRow
    stays attached to the original typing proof even when the carrier grows. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredRow.
From ManuscriptFormationHeight Require Depth.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticTypedSourceTreeViews
 ArithmeticLeastModelSubstitution ArithmeticTypedVariable ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition data d D T c (a:env):=And(model(a 0)(a 1)(Succ(a 0)))
 (And(Depth.model(a 2)(a 3))(MeasuredRow.pack(a 0)(a 1)(a 2)(a 3)(tj d D T(unary TSort(a 4)))c)).
Definition template:=data(Var 5)(Var 6)(Var 7)(Var 8)Var.
Definition typed z d D T c:=RoundLogic.locals 5 z template[d;D;T;c](fun _=>Zero).
Lemma moved z d D T c f:rename_formula f(typed z d D T c)=typed(rn f z)(rn f d)(rn f D)(rn f T)(rn f c).
Proof. unfold typed;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma applied z d D T c s:subst_formula s(typed z d D T c)=typed(st s z)(st s d)(st s D)(st s T)(st s c).
Proof. unfold typed;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma bounded_typed z d D T c:bounded(typed z d D T c).
Proof.
 apply RoundLogic.locals_bounded;unfold template,data;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[apply(ArithmeticLeastModelSubstitution.least_bounded _ _ _ (ArithmeticRelativeHornSyntax.operator_bounded _ _ _ _))|apply MeasuredRow.bounded_pack].
Qed.
Lemma fields d D T c a:RoundLogic.call template(RoundLogic.front 5 a++[d;D;T;c])(fun _=>Zero)=data d D T c a.
Proof.
 unfold RoundLogic.call,template,data;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,Depth.model_sub.
 unfold MeasuredRow.pack at 1;rewrite RoundLogic.locals_sub;reflexivity.
Qed.
Theorem put G z d D T c a (fits:forall i,i<5->derives G(Le(a i)z))(evidence:derives G(data d D T c a)):
 derives G(typed z d D T c).
Proof. eapply(RoundLogic.introduce G 5 _ _ _ _ a fits);rewrite fields;exact evidence. Qed.
Theorem read G z d D T c Z (old:derives G(typed z d D T c))
 (use:forall J f,mv G J f->forall a,(forall i,i<5->derives J(Le(a i)(rn f z)))->
 derives J(data(rn f d)(rn f D)(rn f T)(rn f c)a)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 5 _ _ _ _ _ old);intros J f m a fits rows.
 cbn [map] in rows;rewrite fields in rows;exact(use J f m a fits rows). Qed.
Print Assumptions bounded_typed.
Print Assumptions put.
Print Assumptions read.
