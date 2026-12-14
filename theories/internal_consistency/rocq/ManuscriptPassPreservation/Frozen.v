(** Every actual pass on a sort, variable or product keeps both trees and
    can reuse the entire six-rule certificate, including any conversions. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticQuantifierBlocks.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews LinkFunction PassFunction.
From ManuscriptArithmeticTyping Require Import GradeInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Inductive head:=sort_head|variable_head|product_head.
Definition shape_of q:=match q with sort_head=>universe|variable_head=>index|product_head=>pi end.
Lemma outputs G V W U H d q l r h x y c
 (M:derives G(table V W U H))(P:derives G(pass V H d (form(shape_of q)l r)h x y c)):
 derives G(triple x y c (form(shape_of q)l r)h Zero).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Tree _ _ M P);intros k ok op J f a mv F C I O.
 destruct (dormant k)eqn:K.
 - destruct (dormant_shape k a K)as [s [v z]].
   pose proof(F 3)as X;pose proof(F 4)as Y;pose proof(F 5)as N;rewrite s in X;rewrite v in Y;rewrite z in N.
   apply and_intro;[eapply transitivity;[apply symmetry;exact X|exact(F 1)]|apply and_intro].
   + eapply transitivity;[apply symmetry;exact Y|exact(F 2)].
   + apply symmetry;exact N.
 - destruct(active_kind _ op K)as [->| ->];apply false_elim;
   pose proof(F 1)as e;cbn [project pass_args nth] in e;rewrite form_ren in e.
   + exact(different J lambda (shape_of q) (a 1)(a 2) _ _ ltac:(destruct q;discriminate) e).
   + exact(different J app (shape_of q) (a 1)(a 2) _ _ ltac:(destruct q;discriminate) e).
Qed.
Definition kept V H n D E p x T g h y c:=And(typed V H n D E p x T g)(And(Eq y h)(Eq c Zero)).
Theorem preserve G V W U H TV TH n D E p T g d q l r h x y c
 (M:derives G(table V W U H))(P:derives G(pass V H d (form(shape_of q)l r)h x y c))
 (B:derives G(typed TV TH n D E p (form(shape_of q)l r) T g)):
 derives G(kept TV TH n D E p x T g h y c).
Proof.
 pose proof(outputs _ _ _ _ _ _ _ _ _ _ _ _ _ M P)as O.
 apply and_intro;[|exact(and_right _ _ _ O)].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;p;form(shape_of q)l r;T;g]);[|exact B].
 repeat split;first[apply eq_reflexivity|apply symmetry;exact(and_left _ _ _ O)|exact tt].
Qed.
Definition sentence q:=let s:=form(shape_of q)(Var 5)(Var 4)in ArithmeticQuantifierBlocks.alls 19
 (Imp(table (Var 18)(Var 17)(Var 16)(Var 15))
 (Imp(pass(Var 18)(Var 15)(Var 6)s(Var 3)(Var 2)(Var 1)(Var 0))
 (Imp(typed(Var 14)(Var 13)(Var 12)(Var 11)(Var 10)(Var 9)s(Var 8)(Var 7))
 (kept(Var 14)(Var 13)(Var 12)(Var 11)(Var 10)(Var 9)(Var 2)(Var 8)(Var 7)(Var 3)(Var 1)(Var 0))))).
Theorem uniform q:derives [] (sentence q).
Proof. do 19 apply all_intro;do 3 apply imp_intro;eapply preserve;[apply under,under,here|apply under,here|apply here]. Qed.
Print Assumptions uniform.
