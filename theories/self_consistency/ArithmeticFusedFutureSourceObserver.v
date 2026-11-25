(** Select the source classifier before pricing the compact term worker.
    Both physical and classification prefixes have the same small source
    scope table bound. Original Wf at the root and at the current binder
    supplies the two context facts needed to compare independent tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticDomainSyntax ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetLimits ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetLimitActions ArithmeticTypingOffsetCarrier ArithmeticTypedOffsetPrefix ArithmeticOffsetContextData ArithmeticFixedOriginInterpretation ArithmeticPrefixClassifierSyntax
 ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftActions ArithmeticContextLookupModelSyntax ArithmeticFusedOffsetObserver ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider
 ArithmeticFusedFutureCommonObserver ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureSourcePrefix ArithmeticFusedFutureSourceClassifier.
Module ArithmeticFusedFutureSourceObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module A:=ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics.
Module H:=ArithmeticFusedFutureCommonObserver.ArithmeticFusedFutureCommonObserver.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module Z:=ArithmeticFusedFutureSourcePrefix.ArithmeticFusedFutureSourcePrefix.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation wf T C n D:=(fact T (Succ C) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]).
Definition data C:=Add (ArithmeticContextLookupModelSyntax.completion_limit (ArithmeticTypingOffsetLimits.scope C Zero Zero Zero)) ArithmeticFusedOffsetObserver.floor.
Definition prefix C h R N q:=A.selected C R N h Zero (data C) q.
Definition priced G C h R N q (V:derives G (ready (prefix C h R N q))):derives G (Le (data C) (Q.out_bound (prefix C h R N q))).
Proof. eapply transitive;[apply A.data_input|apply A.input_output;exact V]. Defined.
Definition room G C h R N q (V:derives G (ready (prefix C h R N q))):derives G (H.room (prefix C h R N q) Zero).
Proof. pose proof (priced _ _ _ _ _ _ V) as budget. assert (cap:derives G (Le ArithmeticFusedOffsetObserver.floor (Q.out_bound (prefix C h R N q)))) by
 (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact budget]).
 apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact cap]|eapply transitive;[|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ V)];
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact cap]].
Defined.
Lemma data_ren C f:rn f (data C)=data (rn f C).
Proof. unfold data;cbn [rename_term];rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename,ArithmeticTypingOffsetLimitActions.scope_rename;reflexivity. Qed.
Lemma prefix_ren C h R N q f:Q.rename_parameters f (prefix C h R N q)=prefix (rn f C) (rn f h) (rn f R) (rn f N) (fun i=>rn f (q i)).
Proof. unfold prefix;rewrite ArithmeticSupportedLiftActions.selected_rename,data_ren;reflexivity. Qed.
Local Opaque data.
Definition construct G C h X
 (step:forall J f,mv G J f->forall R N q U I,derives J (ready (prefix (rn f C) (rn f h) R N q))->
 derives J (conditions (H.observer (prefix (rn f C) (rn f h) R N q) Zero U I))->derives J (rename_formula f X)):derives G X.
Proof. eapply (ArithmeticFusedZeroModelChoice.offset G C h Zero (data C) X);intros J f shift R N q V.
 rewrite data_ren in V. pose (P:=prefix (rn f C) (rn f h) R N q).
 eapply (B.observer J P Zero _ V (room _ _ _ _ _ _ V));intros J' g lift U I M.
 pose proof (lift _ (V:derives J (ready P))) as Q0;rewrite ArithmeticTypingOffsetSetup.conditions_rename in Q0.
 unfold P in Q0,M;rewrite prefix_ren,!ArithmeticEquality.rename_term_comp in Q0,M.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact (step _ _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ shift lift) _ _ _ U I Q0 M).
Defined.
Local Transparent data.
Section Source.
Variables (G:list formula) (C h R N Rs Ns raw storage:term) (q p:nat->term) (U I:term).
Let V:=prefix C h R N q.
Let P:=A.selected C Rs Ns h raw storage p.
Let O:=H.observer V Zero U I.
Variable chosen:derives G (ready V).
Variable physical:derives G (ready P).
Variable high:derives G (conditions O).
Variables n D d X:term.
Variable root:derives G (wf N C n D).
Variable local_wf:derives G (wf N C (Add n d) X).
Variable frame:derives G (ArithmeticTypedOffsetPrefix.state P n D d X).
Variable depth:derives G (Le d h).
Let small:=ArithmeticTypingOffsetCarrier.wf_scope G V (Add n d) X chosen local_wf.
Definition start:derives G (Z.start P V n D d X (Q.scope_bound V) (Q.scope_table V)).
Proof. unfold Z.start;repeat first [exact physical|exact chosen|apply reflexive|exact (A.depth_cover G C Rs Ns h raw storage p _ depth)|
 exact (A.depth_cover G C R N h Zero (data C) q _ depth)|exact (ArithmeticTypingOffsetCarrier.wf_scope G V n D chosen root)|exact frame|
 exact (ArithmeticTypingOffsetModels.scope_original G V chosen)|exact small|apply and_intro].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (priced _ _ _ _ _ _ chosen)].
Defined.
Definition classify r A0 (stored:derives G (ArithmeticPrefixClassifierSyntax.entry P r n D d A0)):
 derives G (ArithmeticTypedEnvironmentSyntax.classified O r (Add n d) X A0).
Proof. eapply (ArithmeticFusedFutureSourceClassifier.classify G P V O r n D d X A0 (Q.scope_bound V) (Q.scope_table V));
 [exact start|apply reflexive|exact local_wf|exact high|apply reflexive|apply reflexive|exact depth| |exact stored].
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G (Q.scope_table V) (Succ (Q.scope_bound V)) Context [Add n d;X] 1 small)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
End Source.
End ArithmeticFusedFutureSourceObserver.
Print Assumptions ArithmeticFusedFutureSourceObserver.construct.
Print Assumptions ArithmeticFusedFutureSourceObserver.classify.
