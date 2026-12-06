(** A universe can be retyped in the actual parent context. Its source
    typing supplies the numeral observation, independently of source depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticNormalizedFacts ArithmeticCallSyntax ArithmeticNormalCallBounds ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticFusedSpineSortResult
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroSelection ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticTypingInversion ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticAuxiliaryTypingConstructors ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses.
Module ArithmeticSortEndpointTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation base:=(srt(nc 0)).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation raw P op xs:=(ArithmeticCheckerFacts.fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation room:=ArithmeticFusedSpineSortResult.room.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation aux:=ArithmeticNormalizedProgram.query.
Local Abbreviation head:=ArithmeticNormalCallBounds.both_head.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition cost n D a:=sum [invoke Natural [a;a];invoke Scope [n;srt a];aux ty [n;D;srt a;base];head n (srt a)].
Lemma cost_sub n D a f:subst_term f (cost n D a)=cost (subst_term f n)(subst_term f D)(subst_term f a).
Proof. unfold cost,sum,aux;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst,ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Lemma height_cost:height (cost (Var 0)(Var 1)(Var 2))<=256. Proof. vm_compute;lia. Qed.
Definition funding G Q P L n D a (MQ:derives G (conditions Q)) (MP:derives G (conditions P))
 (B:derives G (Le (iterate 256 L) (syntax_bound Q))) (F:derives G (Le (iterate 256 L) (normal_bound Q)))
 (bn:derives G (Le n L)) (bd:derives G (Le D L)) (ba:derives G (Le a L)):derives G (room Q P n D a).
Proof.
 assert (all:forall i, derives G (Le (nth i [n;D;a] Zero) L)) by (intros [|[|[|i]]];cbn [nth];try assumption;destruct i;apply zero).
 pose proof (expression_bound (cost (Var 0)(Var 1)(Var 2)) G _ L all) as K;rewrite cost_sub in K.
 assert (H:derives G (Le (cost n D a) (iterate 256 L))) by (eapply transitive;[exact K|apply height_monotone;exact height_cost]).
 unfold room;apply and_intro;[exact MQ|apply and_intro;[exact MP|]].
 repeat first [apply and_intro|solve [eapply transitive with (t:=cost n D a);[unfold cost;ArithmeticFusedZeroSelection.pick|eapply transitive;[exact H|first [exact B|exact F]]]]].
Defined.
Definition any_context G Q P n D n0 D0 a T (W:derives G (room Q P n D a)) (WF:derives G (wf Q n D))
 (H:derives G (typing P n0 D0 (srt a) T)):derives G (typed Q n D (srt a) base).
Proof.
 pose (V:=normal_bound P);pose (R:=syntax_table P);pose (d:=Succ(syntax_bound P));pose (tab:=normal_table P).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TSort V R d tab (Succ V) n0 D0 a T (normal_model G P (and_left _ _ _ (and_right _ _ _ W))) H)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticArgumentPruning.unary_rename.
 match goal with |-derives (?Z::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 4 G V Z);
 let rule:=constr:(ArithmeticNormalizedProgram.typing_sort) in let xs:=constr:([n0;D0;srt a;T]) in
 pose proof (ArithmeticRelativeHornArguments.argument (Z::K) rule R d tab (Succ V) (ArithmeticNormalizedProgram.slot ty) [Var 0;Var 1;srt (Var 2);base] xs 2 eq_refl (here _ _)) as e;
 pose proof (ArithmeticRelativeHornArguments.external_premise (Z::K) rule R d tab (Succ V) (aux ty xs) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as nv end.
 cbn [nth] in e;unfold up in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 eapply (ArithmeticFusedSpineSortResult.at_index _ (up_parameters 4 Q)(up_parameters 4 P)(up 4 n)(up 4 D)(up 4 a)(Var 3)).
 - pose proof (m _ W) as h;rewrite ArithmeticFusedSpineSortResult.room_ren in h;exact h.
 - pose proof (m _ WF) as h;unfold wf in h;rewrite ArithmeticNormalizedFacts.fact_rename in h;exact h.
 - eapply ArithmeticFactTransport.transport;[|exact nv];split;[eapply ArithmeticTreeDeductions.unary_injective;exact e|split;[apply eq_reflexivity|exact tt]].
Defined.
End ArithmeticSortEndpointTyping.
Print Assumptions ArithmeticSortEndpointTyping.any_context.
