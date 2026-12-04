(** Pay for the neutral operator in the actual six-rule table using the
    incoming typing judgment's own address. *)
From Stdlib Require Import List Lia.
From ManuscriptDegreeDescent Require Export DegreeCaps.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows HeadFacts GradeInduction StoppedHead.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews LinkFunction.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticPairDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation pm:=ArithmeticStructuralCallBounds.pair_monotone.
Local Abbreviation weak:=ArithmeticCallBounds.forget_successor.
Definition room V s:=Le(invoke Positive[s]) V.
Lemma typed_room G V H n D E c s T g (row:derives G(typed V H n D E c s T g)):derives G(room V s).
Proof.
 eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ row)].
 apply pm;[apply zero|]. do 4 (eapply transitive;[|apply weak,ArithmeticPairDeductions.right_bound]).
 apply pm;[apply reflexive|apply zero].
Qed.
Lemma subroom G V s t (le:derives G(Le s t))(r:derives G(room V t)):derives G(room V s).
Proof. eapply transitive;[|exact r];apply pm;[apply reflexive|apply pm;[exact le|apply reflexive]]. Qed.
Lemma local_bound G V s (r:derives G(room V s)):derives G(Le s V).
Proof. eapply transitive;[exact(ArithmeticCallBounds.call_field G Positive[s]0)|exact r]. Qed.
Lemma room_ren V s f:rename_formula f(room V s)=room(rename_term f V)(rename_term f s).
Proof. unfold room;cbn [rename_formula];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma room_sub V s f:subst_formula f(room V s)=room(subst_term f V)(subst_term f s).
Proof. unfold room;cbn [subst_formula];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma neutral G V H R m q x y (good:q<>lambda)(md:derives G(TypingProgram.model V R m H))
 (r:derives G(room V(form q x y)))(child:match q with app=>derives G(inert V H x)|_=>unit end):
 derives G(inert V H(form q x y)).
Proof.
 pose(a:=fun i=>nth i [x;y] Zero).
 assert(b:derives G(Le (form q x y) V))by(exact(local_bound _ _ _ r)).
 destruct q;try contradiction.
 all:first [eapply (TypingRows.install G V R m H neutral_sort a)|eapply (TypingRows.install G V R m H neutral_var a)|eapply (TypingRows.install G V R m H neutral_pi a)|eapply (TypingRows.install G V R m H neutral_app a)];[exact md| | |apply eq_reflexivity|apply eq_reflexivity|exact r].
 all:try apply eq_reflexivity;try solve[apply and_intro;[exact child|apply eq_reflexivity]].
 all:unfold a;intros [|[|j]] lim;cbn [nth TypingRows.arity] in *;try lia.
 all:eapply transitive;[|exact b];
 first[apply weak,ArithmeticBinaryConstructors.first_bound|apply weak,ArithmeticBinaryConstructors.second_bound|apply weak,ArithmeticPairDeductions.right_bound].
Qed.
Lemma stop G V H q x y t (eq:derives G(Eq(form q x y)t))
 (op:match q with app=>derives G(inert V H x)|_=>unit end):derives G(stopped V H t).
Proof.
 unfold stopped;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G V
  (Eq(ArithmeticClauseFormula.up 2 t)(ap(Var 1)(Var 0)))).
 pose proof(m _ eq)as E;cbn [rename_formula] in E;rewrite RawViews.form_ren in E.
 pose proof(ArithmeticEquality.transitivity _ _ _ _ E (here _ _))as both.
 destruct q. 1-4:apply false_elim;exact(LinkFunction.different _ _ app _ _ (Var 1)(Var 0) ltac:(discriminate) both) ||
 (eapply ArithmeticTreeDeductions.unary_distinct;[|exact both];discriminate).
 pose proof(m _ op)as N;unfold inert in N;rewrite fact_rename in N.
 eapply change_head;[exact(ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ both)|exact N].
Qed.
Print Assumptions typed_room.
Print Assumptions neutral.
Print Assumptions stop.
