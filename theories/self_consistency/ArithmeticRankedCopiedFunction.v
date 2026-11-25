(** Both grades at a variable-headed application match the original
    product declaration across any typed insertion, including under binders.
    Construct the shifted product and its two fields from the declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOperations ArithmeticTypingOffsetModels ArithmeticTypingOffsetTransport ArithmeticOffsetShiftNodeView ArithmeticOffsetContextData ArithmeticIndexOffset ArithmeticSourceModelWitnesses ArithmeticRankStampOffsetGrade ArithmeticRankedLookupInterfaces ArithmeticRankedProductOffset ArithmeticSelectedDeclarationTransport ArithmeticFusedFutureEntry ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRankedCopiedFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rn:=rename_term.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation ins:=ArithmeticRankedProductOffset.insert.
Local Abbreviation offset:=ArithmeticRankedProductOffset.offset.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation name:=(unary TVar).
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
(** n,D,k,E,i,j,name,U,V,A,B,source sorts and grades a,x,b,y, caller
    sorts and grades c,u,e,v, and the sort of the original product. *)
Definition depth F (p:fs):=Add (p 0) (O.amount F).
Definition result (p:fs):=And (Eq (p 16) (p 12)) (Eq (p 18) (p 14)).
Record inputs G F Y (p:fs):=Input {
 frame:derives G (cond F);observer:derives G (models Y);
 insertion:derives G (ins F (p 0) (p 1) (p 2) (p 3));
 declaration:derives G (lookup (src F) (p 1) (p 4) (Pi (p 7) (p 8)));
 whole:derives G (typing (src F) (p 0) (p 1) (Pi (p 7) (p 8)) (Sort (p 19)));
 formed:derives G (grades (src F) (p 0) (p 1) (p 7) (p 8) (p 11) (p 12) (p 13) (p 14));
 index:derives G (ArithmeticIndexOffset.offset (p 2) (O.amount F) (p 4) (p 5));
 variable:derives G (typing Y (depth F p) (p 3) (name (p 6)) (Pi (p 9) (p 10)));
 numeral:derives G (number Y (p 6) (p 5));
 caller:derives G (grades Y (depth F p) (p 3) (p 9) (p 10) (p 15) (p 16) (p 17) (p 18))}.
Arguments frame {G F Y p} _.
Arguments observer {G F Y p} _.
Arguments insertion {G F Y p} _.
Arguments declaration {G F Y p} _.
Arguments whole {G F Y p} _.
Arguments formed {G F Y p} _.
Arguments index {G F Y p} _.
Arguments variable {G F Y p} _.
Arguments numeral {G F Y p} _.
Arguments caller {G F Y p} _.
Local Ltac take m H rule:=let z:=fresh in pose proof (m _ H) as z;rewrite rule in z;cbn [map rename_term] in z;repeat rewrite ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in z;exact z.
Definition lift G F Y p K f (m:ext G K f) (I:inputs G F Y p):inputs K (O.rename_parameters f F) (ArithmeticHereditaryNormalSetup.rename_parameters f Y) (ren f p).
Proof. destruct I as [C M N L D S J A I E];constructor;first [take m C ArithmeticTypingOffsetSetup.conditions_rename|take m M ArithmeticTypedSourceTransfer.models_rename|unfold ins in N|-*;take m N ArithmeticOffsetContextData.insertion_rename|unfold lookup in L|-*;take m L fact_rename|take m D typing_rename|take m S ArithmeticRankedLookupInterfaces.grades_ren|take m J ArithmeticIndexOffset.offset_rename|take m A typing_rename|take m I number_rename|take m E ArithmeticRankedLookupInterfaces.grades_ren].
Defined.
Definition selected G F Y p u a b (I:inputs G F Y p) (P:derives G (offset F (p 2) (Pi (p 7) (p 8)) u))
 (E:derives G (Eq u (Pi a b))) (A:derives G (offset F (p 2) (p 7) a)) (B:derives G (offset F (Succ (p 2)) (p 8) b)):derives G (result p).
Proof.
 pose proof (ArithmeticTypingOffsetTransport.lookup_transport G F _ _ _ _ _ _ _ _ (frame I) (insertion I) (declaration I) P (index I)) as L.
 assert (L':derives G (lookup (dst F) (p 3) (p 5) (Pi a b))) by (eapply ArithmeticFactTransport.transport;[|exact L];repeat split;first [apply eq_reflexivity|exact E|exact tt]).
 eapply (ArithmeticRankedLookupInterfaces.recover G Y (dst F));[exact (observer I)|apply and_intro;[exact (ArithmeticTypingOffsetModels.target_original _ _ (frame I))|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ (frame I))]|exact (variable I)|exact (numeral I)|exact L'|exact (caller I)|exact (ArithmeticRankedProductOffset.components G F _ _ _ _ _ _ _ _ _ _ _ _ (frame I) (insertion I) (formed I) A B)].
Defined.
Definition split_product G F Y p u (I:inputs G F Y p) (P:derives G (offset F (p 2) (Pi (p 7) (p 8)) u)):derives G (result p).
Proof.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.PiNode _ _ _ _ (p 2) (O.amount F) (p 7) (p 8) u (ArithmeticTypingOffsetOperations.offset_model _ _ (frame I)) P) as V.
 eapply eliminate;[|exact V];unfold raise.
 match goal with |-derives (?D::?K) _=>pose (f:=fun i=>2+i);pose (m:=ArithmeticSourceModelWitnesses.under_block 2 G (O.offset_bound F) D);pose proof (here K D) as part end.
 pose proof (m _ P) as pp;unfold offset in pp;rewrite fact_rename in pp;cbn [map rename_term] in pp;rewrite ArithmeticBinaryConstructors.binary_rename in pp.
 eapply (selected _ (O.rename_parameters f F) (ArithmeticHereditaryNormalSetup.rename_parameters f Y) (ren f p) (rn f u) (Var 1) (Var 0) (lift G F Y p _ f m I) pp);first [eapply and_left;exact part|eapply and_left;eapply and_right;exact part|do 2 eapply and_right;exact part].
Defined.
Theorem matches G F Y p (I:inputs G F Y p):derives G (result p).
Proof.
 pose proof (ArithmeticTypingOffsetCarrier.subject_offset G F _ _ _ _ (p 2) (frame I) (ArithmeticTypingOffsetTransport.cutoff _ _ _ _ _ _ (frame I) (insertion I)) (whole I)) as W.
 eapply ArithmeticRankStampOffsetGrade.expose;[exact W|];intros K f m u O0;rewrite ArithmeticBinaryConstructors.binary_rename in O0.
 exact (split_product K (O.rename_parameters f F) (ArithmeticHereditaryNormalSetup.rename_parameters f Y) (ren f p) u (lift _ _ _ _ _ f m I) O0).
Qed.
End ArithmeticRankedCopiedFunction.
Print Assumptions ArithmeticRankedCopiedFunction.matches.
