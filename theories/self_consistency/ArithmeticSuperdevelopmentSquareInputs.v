(** A bounded instance in the large output graph supplies an actual body
    development and every input of the simultaneous open-substitution row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentBinder ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSquareEntry.
Module ArithmeticSuperdevelopmentSquareInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels.ArithmeticSuperdevelopmentSubstitutionActionModels.
Local Abbreviation room:=ArithmeticSuperdevelopmentSquareEntry.room.
Local Abbreviation width:=ArithmeticSuperdevelopmentSquareEntry.width.
Local Abbreviation fields:=ArithmeticSuperdevelopmentSubstitutionSquare.fields.
Local Abbreviation scoped:=ArithmeticSuperdevelopmentSquareAt.scoped.
Local Abbreviation optional:=ArithmeticSuperdevelopmentBinder.observed.
Definition data G p L n b c x y u v (F:settings G p) (M:derives G (room p L)) (Box:fields G L [v;u;y;x;c;b;n])
 (S:derives G (scoped (p 5) (Succ (p 4)) n b x)) (B:derives G (optional (p 10) (p 11) (Succ n) b c)) (X:derives G (target p n x y))
 (U:derives G (fact (p 9) (Succ (p 8)) Substitute [Zero;x;b;u])) (V:derives G (fact (p 9) (Succ (p 8)) Substitute [Zero;y;c;v])):
 derives G (And (observed p (Succ n) b c) (inputs p (Succ n) b c n Zero x y u v)).
Proof.
 pose proof (and_left _ _ _ M) as bound;pose proof (Box 6 ltac:(cbn;lia)) as N;cbn [nth] in N.
 pose proof (Box 5 ltac:(cbn;lia)) as BB;pose proof (Box 4 ltac:(cbn;lia)) as CC;pose proof (Box 3 ltac:(cbn;lia)) as XX;pose proof (Box 2 ltac:(cbn;lia)) as YY;cbn [nth] in BB,CC,XX,YY.
 assert (S0:derives G (Le (Succ L) (p 13))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact bound]).
 pose proof (transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ N) S0) as n1.
 assert (seed:forall t,derives G (Le t L)->derives G (Le t (p 13))) by (intros t H;eapply transitive;[apply successor_right;exact H|exact S0]).
 assert (bs:derives G (Le (Add (Succ n) b) (p 13))) by (eapply transitive;[eapply ArithmeticAdditionOrder.monotone;[apply ArithmeticSuccessorDeductions.successor_monotone;exact N|exact BB]|exact bound]).
 assert (xs:forall t,derives G (Le t L)->derives G (Le (Add n t) (p 13))) by (intros t H;eapply transitive;[eapply ArithmeticAdditionOrder.monotone;[apply successor_right;exact N|exact H]|exact bound]).
 pose proof (and_left _ _ _ S) as sb;pose proof (and_right _ _ _ S) as sx.
 pose proof (ArithmeticSuperdevelopmentSquareEntry.body_option G p L (Succ n) b c F M sb bs B) as bc.
 pose proof (post G p (Succ n) b c F bc sb) as sc.
 pose proof (post G p n x y F (ArithmeticSuperdevelopmentSquareEntry.body G p L n x y F M sx (xs x XX) X) sx) as sy.
 pose proof (ArithmeticSuperdevelopmentSubstitutionArgumentAction.profile (arguments F)) as pf.
 apply and_intro;[exact bc|];unfold inputs;repeat first [apply eq_reflexivity|apply zero|exact (xs b BB)|exact sb|exact (ArithmeticSuperdevelopmentSubstitutionArgument.seed G p n x pf sx (seed x XX))|exact (ArithmeticSuperdevelopmentSubstitutionArgument.seed G p n y pf sy (seed y YY))|exact (ArithmeticSuperdevelopmentSquareEntry.argument G p L n x y F M sx (xs x XX) X)|exact (ArithmeticSuperdevelopmentSquareEntry.narrow G p n b x u F n1 (seed b BB) (seed x XX) sb sx U)|exact (ArithmeticSuperdevelopmentSquareEntry.narrow G p n c y v F n1 (seed c CC) (seed y YY) sc sy V)|apply and_intro].
Qed.
End ArithmeticSuperdevelopmentSquareInputs.
Print Assumptions ArithmeticSuperdevelopmentSquareInputs.data.
