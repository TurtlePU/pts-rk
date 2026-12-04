(** Recover the omitted classifier scope from the original variable context
    by following the literal source extensions back to the cut root. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require Digit Tape.
From ManuscriptCutContext Require Path.
From ManuscriptCutTip Require TipState Step.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticContextSuccessorView ArithmeticCallArguments ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Definition claim (p:env) D i:=Imp(row(p 0)(p 1)Context[Succ(Add(p 2)i);D])(row(p 0)(p 1)Scope[p 2;p 3]).
Definition test:=claim(tailvars 6)(Var 1)(Var 5).
Lemma literal p v i:Digit.holds test p v i=claim p(v 1)i.
Proof. unfold Digit.holds,test,RoundLogic.call at 1;unfold claim;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Definition given:=Tape.Assumptions (fun _ p=>model(p 0)(p 1)(Succ(p 0))) (fun _ _ _=>model_rename _ _ _ _).
Lemma respects:Digit.respects test.
Proof. intros G p v w i same old;rewrite literal in old|-*;apply imp_intro;eapply imp_elim;[apply under,old|].
 eapply two_equal;[apply eq_reflexivity|apply under,ArithmeticEquality.symmetry;exact(TipState.coordinate G v w 1 ltac:(lia)same)|apply here]. Qed.
Lemma advance:Tape.advance true given test.
Proof. intros G e p i v x y raw cap link old;rewrite literal in old|-*;apply imp_intro;eapply imp_elim;[apply under,old|].
 apply and_left with(B:=row(p 0)(p 1)Scope[Succ(Add(p 2)i);v 10]).
 eapply ArithmeticContextSuccessorView.children;[apply under,raw|].
 eapply two_equal;[apply ArithmeticEquality.successor,arithmetic,addition_successor|apply eq_reflexivity|apply here].
Qed.
Theorem from_tip G e w T seed n m (raw:derives G(model(e 1)(e 2)(Succ(e 1))))
 (geo:derives G(CutFrames.geometry e))(cap:derives G(Le(w 5)(e 1)))(trace:derives G(CutFrames.traces true e w T seed))
 (eq:derives G(Eq m(Succ(Add n(w 5)))))(ctx:derives G(row(e 1)(e 2)Context[m;w 1])):
 derives G(row(e 1)(e 2)Scope[n;e 14]).
Proof.
 pose(p:=fun j=>nth j[e 1;e 2;n;e 14]Zero).
 assert(base:derives G(Digit.holds test p(CutAppBase.base e)Zero)).
 { rewrite literal;apply imp_intro.
   eapply and_right,ArithmeticContextSuccessorView.children;[apply under,raw|].
   eapply two_equal;[apply ArithmeticEquality.successor,arithmetic,addition_zero|apply eq_reflexivity|apply here]. }
 assert(fit:derives G(Le(CutSpine.tip(CutAppBase.base e))(CutSpine.word e))).
 { eapply Path.root_price;[exact(and_left _ _ _ geo)|exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo)))))]. }
 pose(inv:=Tape.walk G true given test e p T(w 5)(CutAppBase.base e)w ltac:(apply bounded_imp;apply fact_bounded)
   respects advance raw fit cap(and_right _ _ _ trace)base).
 rewrite literal in inv;apply(imp_elim _ _ _ inv);eapply two_equal;[exact eq|apply eq_reflexivity|exact ctx].
Qed.
Print Assumptions from_tip.
