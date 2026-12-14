(** Fixed-observer downward retyping of arbitrary sorted normal outputs is
    reduced inside EA to its bounded neutral application clause. Source
    typing inverts into four possible constructors at a literal sort. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalizedInversion ArithmeticRelativeArgumentPruning ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticFusedWorkerRow ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedNormalRetyping ArithmeticFusedNormalRetypingNeutral ArithmeticFusedNormalRetypingProduct ArithmeticFusedNormalRetypingLeaves
 ArithmeticFusedSpineLength ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets ArithmeticRawExponentBudget ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedNormalRetypingInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedNormalRetyping.ArithmeticFusedNormalRetyping ArithmeticFusedNormalRetypingNeutral.ArithmeticFusedNormalRetypingNeutral.
Local Abbreviation room:=ArithmeticFusedNormalRetypingLeaves.room.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation vr:=(unary TVar).
Local Abbreviation ap:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation Ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation q:=ArithmeticNormalizedProgram.query.
Local Abbreviation slot:=ArithmeticNormalizedProgram.slot.
Local Abbreviation tySort:=ArithmeticNormalizedProgram.typing_sort.
Local Abbreviation tyVar:=ArithmeticNormalizedProgram.typing_variable.
Local Abbreviation tyPi:=ArithmeticNormalizedProgram.typing_product.
Local Abbreviation tyAp:=ArithmeticNormalizedProgram.typing_application.
Definition possible:=[tySort;tyVar;tyPi;tyAp].
Definition sorted_plan:ArithmeticRelativeArgumentPruning.plan (slot Ty) 3 TSort (ArithmeticNormalizedProgram.selected Ty) possible.
Proof. unfold ArithmeticNormalizedProgram.selected,possible;ArithmeticNormalizedInversion.build_plan. Defined.
Section Cases.
Context (G:list formula) (S K:parameters) (w root r t n D c cv:term) (M:derives G (room S K w root r))
 (A:derives G (applications S K w root r)).
Let V:=normal_bound S.
Let R:=syntax_table S.
Let d:=Succ (syntax_bound S).
Let T:=normal_table S.
Let xs:=[n;D;t;srt c].
Let target:=clause S K w root r t n D c cv.
Local Ltac expose rule args cnt :=
 unfold ArithmeticRelativeHornCases.branch,target,raise;rewrite clause_ren;
 match goal with |-derives (?F::?J) _=>
 let Z:=constr:(F::J) in
 pose proof (ArithmeticRelativeHornArguments.argument Z rule R d T (Succ V) (slot Ty) args xs 2 eq_refl (here J F)) as eq;
 cbn [xs nth] in eq;
 eapply ArithmeticFusedNormalRetypingNeutral.congruence;[exact eq|]
 end.
Local Ltac resources cnt :=
 let X:=fresh "models" in pose proof (push cnt V G _ M) as X;unfold raise in X;rewrite ArithmeticFusedNormalRetypingLeaves.room_ren in X;
 do 3 apply under;exact X.
Definition leaf (v:bool):ArithmeticRelativeHornCases.branch (if v then tyVar else tySort) G V R d T (Succ V) (q Ty xs) target.
Proof.
 destruct v.
 - expose tyVar [Var 0;Var 1;vr (Var 2);Var 4] 5. apply imp_intro,imp_intro.
   eapply (ArithmeticFusedNormalRetypingLeaves.leaves _ true);[resources 5|apply here].
 - expose tySort [Var 0;Var 1;srt (Var 2);srt (nc 0)] 4. apply imp_intro,imp_intro.
   eapply (ArithmeticFusedNormalRetypingLeaves.leaves _ false);[resources 4|apply here].
Defined.
Definition product:ArithmeticRelativeHornCases.branch tyPi G V R d T (Succ V) (q Ty xs) target.
Proof.
 expose tyPi [Var 0;Var 1;pi (Var 2) (Var 3);srt (Var 10)] 12. apply imp_intro,imp_intro.
 eapply ArithmeticFusedNormalRetypingProduct.product;[eapply and_left;resources 12|apply under,here|apply here].
Defined.
Definition application:ArithmeticRelativeHornCases.branch tyAp G V R d T (Succ V) (q Ty xs) target.
Proof.
 expose tyAp [Var 0;Var 1;ap (Var 2) (Var 3);Var 6] 15.
 eapply use. pose proof (push 15 V G _ A) as P;unfold raise in P;rewrite applications_ren in P. apply under;exact P.
Defined.
Definition cases (TY:derives G (typing S n D t (srt c))):derives G target.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|eapply (ArithmeticNormalizedInversion.selected_view _ Ty 3 TSort possible sorted_plan V R d T (Succ V) xs c);
 [reflexivity|eapply (normal_model _ S);eapply and_left;eapply and_left;exact M|exact TY]].
 split;[exact (leaf false)|split;[exact (leaf true)|split;[exact product|split;[exact application|exact tt]]]].
Defined.
End Cases.
Definition line G S K w root r t (M:derives G (room S K w root r)) (A:derives G (applications S K w root r))
 (IH:derives G (before (property S K w root r) t)):derives G (row S K w root r t).
Proof.
 unfold row;apply introduce,imp_intro.
 pose proof (push 4 (width S) G _ M) as PM;unfold raise in PM;rewrite ArithmeticFusedNormalRetypingLeaves.room_ren in PM.
 pose proof (push 4 (width S) G _ A) as PA;unfold raise in PA;rewrite applications_ren in PA.
 pose proof (push 4 (width S) G _ IH) as PI;unfold raise in PI;rewrite prior_ren in PI.
 eapply imp_elim;[eapply imp_elim;[|apply under;exact PI]|apply here].
 eapply (cases _ (up_parameters 4 S) (up_parameters 4 K) (up 4 w) (up 4 root) (up 4 r) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PA|do 5 eapply and_right;apply here].
Defined.
Definition rows G S K w root r (M:derives G (room S K w root r)) (A:derives G (applications S K w root r)):derives G (All (property S K w root r)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|].
 apply all_intro,imp_intro;unfold property at 2. eapply line.
 - pose proof (renaming _ _ Datatypes.S M) as P;rewrite ArithmeticFusedNormalRetypingLeaves.room_ren in P;apply under;exact P.
 - pose proof (renaming _ _ Datatypes.S A) as P;rewrite applications_ren in P;apply under;exact P.
 - unfold past,insert;rewrite property_ren;apply here.
Defined.
Definition start G w n D t (R:derives G (Le D w)):derives G (frame w (Add n t) t n D).
Proof. apply and_intro;[apply reflexive|apply ArithmeticRawExponentBudget.input,ArithmeticFusedSpineLength.below].
 eapply transitive;[exact R|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition retype G S K w r n D t c cv (M:derives G (room S K w (Add n t) r)) (A:derives G (applications S K w (Add n t) r))
 (DC:derives G (Le D w)) (NR:derives G (Le cv r)) (NC:derives G (ArithmeticTypedSourcePackets.nat_value S c cv))
 (WF:derives G (ArithmeticFusedWorkerRow.wf K n D)) (NT:derives G (ArithmeticHereditaryNormalSyntax.normal S n t)) (TY:derives G (typing S n D t (srt c))):
 derives G (typed K n D t (srt c)).
Proof.
 pose proof (rows _ _ _ _ _ _ M A) as ALL.
 eapply (earlier _ S K w (Add n t) r (Succ t) t n D c cv);[|apply reflexive|].
 - unfold before;apply all_intro,imp_intro,imp_intro. do 2 apply under;exact (fresh_all G _ ALL).
 - apply and_intro;[exact (start _ _ _ _ _ DC)|apply and_intro;[exact NR|apply and_intro;[exact NC|apply and_intro;[exact WF|apply and_intro;assumption]]]].
Defined.
End ArithmeticFusedNormalRetypingInduction.
Print Assumptions ArithmeticFusedNormalRetypingInduction.sorted_plan.
Print Assumptions ArithmeticFusedNormalRetypingInduction.rows.
Print Assumptions ArithmeticFusedNormalRetypingInduction.retype.
