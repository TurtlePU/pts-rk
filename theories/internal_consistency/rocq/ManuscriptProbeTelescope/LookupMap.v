(** Both kinds of telescope lookup have the same three fields. A bounded
    implication transfers each old lookup to its literal index and value. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax
 ArithmeticFactTransport ArithmeticDiscreteOrder ArithmeticSourceModelWitnesses ArithmeticSortedLookupExtension.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition row V H op C i u:=fact H (Succ V) op [C;i;u].
Definition point op V H X K C D i u:=Imp (row V H op C i u) (row X K op D i u).
Definition carries op V H X K C D:=ArithmeticBoundedQuantifierBlocks.alls 2 V
 (point op (up 2 V)(up 2 H)(up 2 X)(up 2 K)(up 2 C)(up 2 D)(Var 1)(Var 0)).
Lemma point_sub op V H X K C D i u s:subst_formula s (point op V H X K C D i u)=
 point op (st s V)(st s H)(st s X)(st s K)(st s C)(st s D)(st s i)(st s u).
Proof. unfold point,row;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma point_ren op V H X K C D i u f:rename_formula f (point op V H X K C D i u)=
 point op (rn f V)(rn f H)(rn f X)(rn f K)(rn f C)(rn f D)(rn f i)(rn f u).
Proof. unfold point,row;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma carries_ren op V H X K C D f:rename_formula f(carries op V H X K C D)=
 carries op (rn f V)(rn f H)(rn f X)(rn f K)(rn f C)(rn f D).
Proof. unfold carries;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma bounded op V H X K C D:ElementaryArithmeticSyntax.bounded(carries op V H X K C D).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;apply fact_bounded. Qed.
Lemma use G op V H X K C D i u (P:derives G(carries op V H X K C D)) (F:derives G(row V H op C i u)):
 derives G(row X K op D i u).
Proof.
 pose (v:=fun j:nat=>match j with 0=>u|_=>i end).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G V _ v ltac:(intros [|j] _;
 apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound _ _ _ _ [C;i;u] 2 F)|exact (field_bound _ _ _ _ [C;i;u] 1 F)]) P) as p.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in p;eapply imp_elim;[exact p|exact F].
Qed.
Lemma pack G op V H X K C D (act:forall J f,mv G J f->forall i u,
 derives J(row (rn f V)(rn f H) op (rn f C) i u)->derives J(row (rn f X)(rn f K) op (rn f D) i u)):
 derives G(carries op V H X K C D).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 apply (act _ (fun i=>2+i));[intros A d;apply under,ArithmeticBoundedQuantifierBlocks.push,d|apply here].
Qed.
Lemma index G V H op C i j u (E:derives G(Eq i j))(F:derives G(row V H op C i u)):
 derives G(row V H op C j u).
Proof. eapply (ArithmeticFactTransport.transport _ _ _ _ [C;i;u]);[|exact F].
 split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|exact tt]]]. Qed.
Lemma by_index G op V H X K C D i u (F:derives G(row V H op C i u))
 (at_zero:forall J f,mv G J f->derives J(row (rn f V)(rn f H) op (rn f C) Zero (rn f u))->
 derives J(row (rn f X)(rn f K) op (rn f D) Zero (rn f u)))
 (at_next:forall J f,mv G J f->forall j,derives J(row (rn f V)(rn f H) op (rn f C) (Succ j) (rn f u))->
 derives J(row (rn f X)(rn f K) op (rn f D) (Succ j) (rn f u))):derives G(row X K op D i u).
Proof.
 eapply ArithmeticSortedLookupExtension.split_index;[intros J f m E|intros J f j m E].
 all:pose proof(m _ F) as L;unfold row in *;rewrite fact_rename in L|-*;cbn [map rn] in L|-*.
 - eapply index;[apply ArithmeticEquality.symmetry;exact E|apply at_zero;[exact m|eapply index;[exact E|exact L]]].
 - eapply index;[apply ArithmeticEquality.symmetry;exact E|apply at_next;[exact m|eapply index;[exact E|exact L]]].
Qed.
Print Assumptions pack.
Print Assumptions use.
