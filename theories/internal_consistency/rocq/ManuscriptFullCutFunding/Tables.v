(** Install the replay board and both taggers alongside the original
    checker which writes the substitution on their full wires. *)
From Stdlib Require Import List Lia.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptFundedBoard Require Three.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveModelTelescope ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticOffsetShiftProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticPositiveModelTelescope.ArithmeticPositiveModelTelescope.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).
Definition requests Q V U A B X:=[original Q;relative Depth.program(up 1 V) Zero Zero;
 relative ArithmeticOffsetShiftProgram.program(up 2 U)(Var 1)(Succ(up 2 Q));
 relative SubjectTags.program(up 3 A)Zero Zero;relative SubjectTags.program(up 4 B)Zero Zero;original(up 5 X);
 relative ArithmeticOffsetShiftProgram.program(up 6 X)(Var 5)(Succ(up 6 Q))].
Record bank G Q V U A B X S H O K L P F:Type:=Bank {
 board:derives G(Three.models Q V U S H O);
 source_tags:derives G(SubjectTags.model A K); result_tags:derives G(SubjectTags.model B L);
 observer:derives G(model X P(Succ X));
 full_offsets:derives G(ArithmeticOffsetShiftProgram.model X S(Succ Q)F(Succ X));
 raw_paid:derives G(Le S(cap Q));depth_paid:derives G(Le H(cap V));offset_paid:derives G(Le O(cap U));
 source_paid:derives G(Le K(cap A));result_paid:derives G(Le L(cap B));observer_paid:derives G(Le P(cap X)); full_offset_paid:derives G(Le F(cap X))
}.
Local Ltac normalize h :=
 unfold raise in h;rewrite Allocate.and_ren in h;
 first[apply and_right in h;first[rewrite original_certificate,model_rename in h|rewrite relative_certificate,relative_model_rename in h]|
       apply and_left in h];
 cbn [length]in h;unfold up,shift_term in h;
 repeat first[rewrite ArithmeticEquality.rename_term_comp in h|progress cbn[rename_term]in h];exact h.
Local Tactic Notation "take" integer(n) ident(rows) :=let h:=fresh in pose proof rows as h;do n apply and_right in h;apply and_left in h;normalize h.
Local Tactic Notation "price" integer(n) ident(rows) :=let h:=fresh in pose proof rows as h;do n apply and_right in h;apply and_left in h;
 unfold raise in h;rewrite Allocate.and_ren in h;apply and_left in h;cbn [rename_formula storage original relative carrier List.length] in h;
 unfold storage in h;cbn [carrier original relative] in h;unfold ArithmeticFiniteSetActions.capacity,up,shift_term in h;
 cbn [rename_term] in h;repeat rewrite ArithmeticEquality.rename_term_comp in h;exact h.

Lemma install G Q V U A B X (rows:derives G(certificates(requests Q V U A B X))):
 bank G(up 7 Q)(up 7 V)(up 7 U)(up 7 A)(up 7 B)(up 7 X)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0).
Proof.
 unfold requests in rows;constructor.
 - apply and_intro;[take 0 rows|apply and_intro;[take 1 rows|take 2 rows]].
 - take 3 rows.
 - take 4 rows.
 - take 5 rows.
 - take 6 rows.
 - price 0 rows.
 - price 1 rows.
 - price 2 rows.
 - price 3 rows.
 - price 4 rows.
 - price 5 rows.
 - price 6 rows.
Qed.
Theorem open_tables G Q V U A B X Z
 (use:forall J f,mv G J f->forall S H O K L P F,bank J(rn f Q)(rn f V)(rn f U)(rn f A)(rn f B)(rn f X)S H O K L P F->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(use_certificates G(requests Q V U A B X)Z).
 refine(use _ (fun i=>7+i) _ (Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0) _).
 - intros F h;apply under;exact(push(requests Q V U A B X)G F h).
 - apply install,here.
Qed.
Print Assumptions open_tables.
