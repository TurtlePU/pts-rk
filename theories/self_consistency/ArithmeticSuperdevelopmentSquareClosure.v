(** The scoped square is an EA deduction about the shared output graph.
    The source and argument uses of that graph are replayed at the smaller
    carriers furnished by the entry bounds before applying substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentBinder ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionAction ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSquareEntry ArithmeticSuperdevelopmentSquareInputs.
Module ArithmeticSuperdevelopmentSquareClosure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionActionModels.ArithmeticSuperdevelopmentSubstitutionActionModels.
Local Abbreviation room:=ArithmeticSuperdevelopmentSquareEntry.room.
Local Abbreviation law:=ArithmeticSuperdevelopmentSquareAt.law.
Local Abbreviation fields:=ArithmeticSuperdevelopmentSubstitutionSquare.fields.
Local Abbreviation scoped:=ArithmeticSuperdevelopmentSquareAt.scoped.
Local Abbreviation optional:=ArithmeticSuperdevelopmentBinder.observed.
Definition at_data G p L n b c x y u v (F:settings G p) (M:derives G (room p L)) (Box:fields G L [v;u;y;x;c;b;n])
 (S:derives G (scoped (p 5) (Succ (p 4)) n b x)) (B:derives G (optional (p 10) (p 11) (Succ n) b c)) (X:derives G (target p n x y))
 (U:derives G (fact (p 9) (Succ (p 8)) Substitute [Zero;x;b;u])) (V:derives G (fact (p 9) (Succ (p 8)) Substitute [Zero;y;c;v])):derives G (target p n u v).
Proof. pose proof (ArithmeticSuperdevelopmentSquareInputs.data G p L n b c x y u v F M Box S B X U V) as d;eapply ArithmeticSuperdevelopmentSubstitutionAction.substitute;[exact F|eapply and_left;exact d|eapply and_right;exact d]. Defined.
Theorem square G p L (F:settings G p) (M:derives G (room p L)):derives G (law (p 10) (p 11) (p 9) (Succ (p 8)) (p 5) (Succ (p 4)) L).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 match goal with |-derives ?K _=>assert (mv:ArithmeticFusedZeroFrameWitnesses.move G K (fun i=>7+i)) by (intros A H;do 5 apply under;exact (push 7 L G _ H)) end.
 pose (q:=ren (fun i=>7+i) p).
 pose proof (ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p _ (fun i=>7+i) mv q (fun _=>eq_refl) F) as f.
 pose proof (mv _ M) as r;rewrite ArithmeticSuperdevelopmentSquareEntry.room_rename in r.
 eapply (at_data _ q (up 7 L) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[exact f|exact r| |do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
 intros i B;do 5 apply under;assert (V:nth i [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6] Zero=Var i) by (destruct i as [|[|[|[|[|[|[|i]]]]]]];cbn in *;first [reflexivity|lia]);rewrite V;apply (ArithmeticClauseAssignments.variable_bound 7 L G i B).
Qed.
End ArithmeticSuperdevelopmentSquareClosure.
Print Assumptions ArithmeticSuperdevelopmentSquareClosure.square.
