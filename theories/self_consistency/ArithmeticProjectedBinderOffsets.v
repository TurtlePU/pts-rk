(** One direct-offset family keeps the original replacement and classifier
    typed and normal throughout a bounded prefix of normalized binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticProjectedBinderWeakening
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffset ArithmeticTypingOffsetHeads ArithmeticTypingOffsetWitnesses ArithmeticTypingOffsetReamount
 ArithmeticTypingContext ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetResults ArithmeticOffsetContextData ArithmeticFixedOriginInterpretation ArithmeticFixedOriginOperations
 ArithmeticSelectedDeclarationTransport ArithmeticSourceModelWitnesses ArithmeticContextInsertionSyntax ArithmeticFormulaActions ArithmeticModelCarrier ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftCoherence
 ArithmeticOffsetShiftExtension ArithmeticFactTransport ArithmeticSourceStageSelection ArithmeticPolynomialWorkerScope ArithmeticTypedSourceTransfer ArithmeticSourceLocations
 ArithmeticTypedModelSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticProjectedBinderOffsets.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst F:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero Zero (out_original F)(out_aux F) Zero Zero).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation ren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation subs:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation sr:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation rawb:=ArithmeticOffsetSubstitutionSetup.raw_source_bound.
Local Abbreviation co:=ArithmeticOffsetSubstitutionSetup.coherence.
Local Abbreviation tx:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition origin P n D x A g gv:=And (typed (src P) n D x A) (And (typed (src P) n D A (srt g)) (raw (src P) Natural [g;gv])).
Definition value P n D x A d E u V:=And (pre P n D d E) (And (off P Zero d x u)(off P Zero d A V)).
Definition judgments P n E u V g:=And (typed (dst P) n E u V) (typed (dst P) n E V (srt g)).
Lemma origin_ren P n D x A g gv f:rename_formula f (origin P n D x A g gv)=origin (ren f P)(rn f n)(rn f D)(rn f x)(rn f A)(rn f g)(rn f gv).
Proof. unfold origin;cbn [rename_formula];rewrite !ArithmeticProjectedBinderWeakening.typed_ren,fact_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma value_ren P n D x A d E u V f:rename_formula f (value P n D x A d E u V)=value (ren f P)(rn f n)(rn f D)(rn f x)(rn f A)(rn f d)(rn f E)(rn f u)(rn f V).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticTypedOffsetPrefix.state_rename,!ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma judgments_ren P n E u V g f:rename_formula f (judgments P n E u V g)=judgments (ren f P)(rn f n)(rn f E)(rn f u)(rn f V)(rn f g).
Proof. unfold judgments;cbn [rename_formula];rewrite !ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition initial G P n D x A g gv (M:derives G (ready P)) (H:derives G (origin P n D x A g gv)):derives G (value P n D x A Zero D x A).
Proof.
 assert (TX:derives G (tx (src P) n D x A)) by (eapply and_left;eapply and_left;exact H).
 assert (TA:derives G (tx (src P) n D A (srt g))) by (eapply and_left;eapply and_left;eapply and_right;exact H).
 apply and_intro.
 - eapply ArithmeticTypedOffsetPrefix.initial;[exact M|exact (ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (ArithmeticTypingOffsetSetup.source_auxiliary _ _ M) TX)].
 - apply and_intro;eapply (ArithmeticFixedOriginOperations.zero_offset _ P n);[exact M|exact (ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ M TX)|exact M|exact (ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ M TA)].
Qed.
Definition at_amount G P n D x A d E u V g gv I (M:derives G (ready (ArithmeticTypingOffsetReamount.at_amount P d I)))
 (H:derives G (origin P n D x A g gv)) (S:derives G (value P n D x A d E u V)) (B:derives G (Le E (seed P))):derives G (judgments P (Add n d) E u V g).
Proof.
 pose (F:=ArithmeticTypingOffsetReamount.at_amount P d I).
 assert (TX:derives G (tx (src P) n D x A)) by (eapply and_left;eapply and_left;exact H).
 assert (TA:derives G (tx (src P) n D A (srt g))) by (eapply and_left;eapply and_left;eapply and_right;exact H).
 assert (NX:derives G (norm (src P) n x)) by (eapply and_right;eapply and_left;exact H).
 assert (NA:derives G (norm (src P) n A)) by (eapply and_right;eapply and_left;eapply and_right;exact H).
 pose proof (ArithmeticTypingOffsetCarrier.typed_context _ F _ _ _ _ M TX) as ctx.
 pose proof (ArithmeticTypedOffsetPrefix.realize _ F n D E M ctx (and_left _ _ _ S) B) as ins.
 pose proof (ArithmeticTypingOffsetWitnesses.classifier _ F n D A g gv Zero M (zero _ _) TA (and_right _ _ _ (and_right _ _ _ H))) as sg.
 pose proof (and_left _ _ _ (and_right _ _ _ S)) as sx;pose proof (and_right _ _ _ (and_right _ _ _ S)) as sa.
 apply and_intro;apply and_intro.
 - eapply and_right;exact (ArithmeticTypingOffset.typing_transport _ F _ _ _ _ _ _ _ _ M TX ins sx sa).
 - exact (ArithmeticTypingOffsetHeads.normal_preserved _ F _ _ _ _ M (zero _ _) NX sx).
 - eapply and_right;exact (ArithmeticTypingOffset.typing_transport _ F _ _ _ _ _ _ _ _ M TA ins sa sg).
 - exact (ArithmeticTypingOffsetHeads.normal_preserved _ F _ _ _ _ M (zero _ _) NA sa).
Qed.
Theorem interpret G P n D x A d E u V g gv (M:derives G (ready P))(H:derives G (origin P n D x A g gv))
 (S:derives G (value P n D x A d E u V)) (D0:derives G (Le d (amount P))) (B:derives G (Le E (seed P))):derives G (judgments P (Add n d) E u V g).
Proof.
 eapply ex_elim;[exact (ArithmeticTypingOffsetReamount.construct _ _ _ M D0)|].
 match goal with |-derives (?V::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G V);pose proof (and_right _ _ _ (here K V)) as mf end.
 unfold shift_formula;rewrite judgments_ren.
 eapply (at_amount _ (ren Datatypes.S P) (rn Datatypes.S n)(rn Datatypes.S D)(rn Datatypes.S x)(rn Datatypes.S A)(rn Datatypes.S d)(rn Datatypes.S E)(rn Datatypes.S u)(rn Datatypes.S V)(rn Datatypes.S g)(rn Datatypes.S gv)(Var 0));[exact mf| | |].
 - pose proof (m _ H) as h;rewrite origin_ren in h;exact h.
 - pose proof (m _ S) as s;rewrite value_ren in s;exact s.
 - exact (m _ B).
Qed.
Definition domain_scope G P C m U (M:derives G (ready P))
 (BD:derives G (Le (ArithmeticPolynomialWorkerScope.capacity C) (scope_bound P))) (BN:derives G (Le m C)) (BU:derives G (Le U C))
 (NU:derives G (norm (dst P) m U)):derives G (fact (scope_table P)(Succ(scope_bound P)) Scope [m;U]).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (Add (out_bound P)(out_aux_bound P)));intros J f R N T S h _ _ _ _ mm.
 pose (F:=ren f P);pose (K:=ArithmeticTypedModelSyntax.instance (Add (out_bound F)(out_aux_bound F)) R N T S).
 pose proof (h _ M) as mf;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mf.
 assert (I:derives J (ArithmeticTypedSourceTransfer.includes (dst F) K)).
 { apply and_intro;[apply and_intro;[exact (ArithmeticTypingOffsetModels.target_original _ _ mf)|exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ mf)]|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mm)|]].
   apply and_intro;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticDigitBounds.extend_left|apply ArithmeticTypedModelSyntax.normal_cover]. }
 rewrite fact_rename;eapply (ArithmeticPolynomialWorkerScope.from_normal J K (rn f C) (scope_bound F)(scope_table F)(rn f m)(rn f U));
 [exact mm|exact (ArithmeticTypingOffsetModels.scope_original _ _ mf)| |exact (h _ BN)|exact (h _ BU)|].
 - pose proof (h _ BD) as bb;cbn [rename_formula] in bb;rewrite ArithmeticPolynomialWorkerScope.capacity_rename in bb;exact bb.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I);pose proof (h _ NU) as nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu;exact nu.
Qed.
Definition local_data P W C n d E U c cv:=And (Le (Succ d) (amount P)) (And (Le (extend E U) (seed P))
 (And (Le W (rawb (subs P))) (And (Le (ArithmeticPolynomialWorkerScope.capacity C) (scope_bound P))
 (And (Le (Add n d) C) (And (Le U C) (And (typed (dst P) (Add n d) E U (srt c)) (raw (dst P) Natural [c;cv]))))))).
Lemma local_data_ren P W C n d E U c cv f:rename_formula f (local_data P W C n d E U c cv)=
 local_data (ren f P)(rn f W)(rn f C)(rn f n)(rn f d)(rn f E)(rn f U)(rn f c)(rn f cv).
Proof. unfold local_data;cbn [rename_formula];rewrite ArithmeticProjectedBinderWeakening.typed_ren,fact_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition successor G P n D x A d E u V g gv W R C U c cv y Z
 (M:derives G (ready P)) (H:derives G (origin P n D x A g gv)) (S:derives G (value P n D x A d E u V))
 (L:derives G (local_data P W C n d E U c cv)) (MR:derives G (model W R (Succ W))) (Y:derives G (fact R (Succ W) Shift [Zero;u;y]))
 (Z1:derives G (off P Zero (Succ d) A Z)):derives G (And (sh P Zero V Z)
 (And (value P n D x A (Succ d)(extend E U) y Z)(judgments P (Add n (Succ d))(extend E U) y Z g))).
Proof.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ M) as ms.
 assert (HD:derives G (Le (Succ d)(sr (subs P)))) by (eapply transitive;[get L|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ M)]).
 assert (TX:derives G (tx (src P) n D x A)) by (eapply and_left;eapply and_left;exact H).
 assert (TU:derives G (typed (dst P) (Add n d) E U (srt c))) by (get L).
 assert (SU:derives G (fact (scope_table P)(Succ(scope_bound P)) Scope [Add n d;U])).
 { eapply domain_scope;[exact M|get L|get L|get L|eapply and_right;exact TU]. }
 pose proof (ArithmeticTypedOffsetPrefix.extension G P n D d E U c cv (scope_bound P)(scope_table P) M HD
 (ArithmeticTypingOffsetCarrier.typed_context _ P _ _ _ _ M TX)(and_left _ _ _ S)(ArithmeticTypingOffsetModels.scope_original _ _ M)
 (ArithmeticTypingOffsetModels.scope_context_bound _ _ M) SU (and_left _ _ _ TU)(and_right _ _ _ TU) ltac:(get L) ltac:(get L)) as prefix.
 assert (sy:derives G (sh P Zero u y)) by (eapply (ArithmeticModelCarrier.original_fact G W (rawb (subs P)) R _ Shift _);[get L|exact MR|exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ ms)|exact Y]).
 pose proof (ArithmeticOffsetShiftExtension.advance _ (subs P) n Zero d x u y ms HD (zero _ _) (ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ M TX)
 (and_left _ _ _ (and_right _ _ _ S)) sy) as oy.
 pose proof (ArithmeticOffsetShiftCoherence.adjacent _ (co (subs P)) Zero d A V Z (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ ms)
 (and_right _ _ _ (and_right _ _ _ S)) Z1) as sz.
 assert (V1:derives G (value P n D x A (Succ d)(extend E U) y Z)) by (apply and_intro;[exact prefix|apply and_intro;assumption]).
 apply and_intro;[exact sz|apply and_intro;[exact V1|eapply interpret;[exact M|exact H|exact V1|get L|get L]]].
Qed.
Theorem advance G P n D x A d E u V g gv W R C U c cv y X
 (M:derives G (ready P)) (H:derives G (origin P n D x A g gv)) (S:derives G (value P n D x A d E u V))
 (L:derives G (local_data P W C n d E U c cv)) (MR:derives G (model W R (Succ W))) (Y:derives G (fact R (Succ W) Shift [Zero;u;y]))
 (use:forall J f Z,ext G J f->derives J (sh (ren f P) Zero (rn f V) Z)->
 derives J (value (ren f P)(rn f n)(rn f D)(rn f x)(rn f A)(Succ (rn f d))(extend (rn f E)(rn f U))(rn f y) Z)->
 derives J (judgments (ren f P)(Add (rn f n)(Succ (rn f d)))(extend (rn f E)(rn f U))(rn f y) Z (rn f g))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticTypingOffsetModels.substitution_conditions _ _ M) as ms.
 assert (HD:derives G (Le (Succ d)(sr (subs P)))) by (eapply transitive;[get L|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ M)]).
 assert (TA:derives G (tx (src P) n D A (srt g))) by (eapply and_left;eapply and_left;eapply and_right;exact H).
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one _ (subs P) n Zero (Succ d) A ms HD (zero _ _) (ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ M TA))|].
 match goal with |-derives (?T::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G T);pose proof (and_right _ _ _ (here K T)) as oz end.
 set (f:=Datatypes.S).
 pose proof (m _ M) as mf;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mf.
 pose proof (m _ H) as hh;rewrite origin_ren in hh.
 pose proof (m _ S) as ss;rewrite value_ren in ss.
 pose proof (m _ L) as ll;rewrite local_data_ren in ll.
 pose proof (m _ MR) as mm;rewrite model_rename in mm.
 pose proof (m _ Y) as yy;rewrite fact_rename in yy.
 pose proof (successor _ (ren f P)(rn f n)(rn f D)(rn f x)(rn f A)(rn f d)(rn f E)(rn f u)(rn f V)(rn f g)(rn f gv)(rn f W)(rn f R)(rn f C)(rn f U)(rn f c)(rn f cv)(rn f y)(Var 0) mf hh ss ll mm yy oz) as out.
 exact (use _ f (Var 0) m (and_left _ _ _ out)(and_left _ _ _ (and_right _ _ _ out))(and_right _ _ _ (and_right _ _ _ out))).
Qed.
End ArithmeticProjectedBinderOffsets.
Print Assumptions ArithmeticProjectedBinderOffsets.interpret.
Print Assumptions ArithmeticProjectedBinderOffsets.advance.
