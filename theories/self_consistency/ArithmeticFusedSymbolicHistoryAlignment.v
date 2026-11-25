(** Read the same projected substitution in two pass observers. The first
    digit agrees by ordinary substitution functionality. Equal-length
    prefixes from that digit have equal endpoints by greedy lockstep. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticGuardedArgumentEndpoint ArithmeticLiftedPassAgreementEffects
 ArithmeticCapturedArgumentEndpoint ArithmeticSourceBetaLeafCases ArithmeticSourceApplicationObservations ArithmeticTypedSourceParallelEntries
 ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicHistoryAlignment.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation value:=ArithmeticTypedSourceParallelContractum.next_value.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.extends.
Lemma compose p f g n t U L r z x:value (ren g (ren f p)) n t U L r z x=value (ren (fun i=>g(f i)) p) n t U L r z x.
Proof. unfold value,ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.contracted,ren;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Definition values G p q n t U r L M u v x y (mp:derives G (frame p))(mq:derives G (frame q))
 (a:derives G (value p n t U L r u x))(b:derives G (value q n t U M r v y)):derives G (And (Eq x y)(Eq u v)).
Proof.
 pose (raw:=ArithmeticLiftedPassAgreementEffects.raw G (p 2)(p 1)(q 2)(q 1) U t x y (and_left _ _ _ mp)(and_left _ _ _ mq)
 (and_left _ _ _ (and_right _ _ _ a))(and_left _ _ _ (and_right _ _ _ b))).
 exact (and_intro _ _ _ raw (ArithmeticCapturedArgumentEndpoint.paired G p q n x y u v r mp mq raw
 (and_right _ _ _ (and_right _ _ _ a))(and_right _ _ _ (and_right _ _ _ b)))).
Defined.
Definition at_rows G p q n t U r L M u v X (mp:derives G (frame p))(mq:derives G (frame q))
 (a:derives G (next p n t U L r u))(b:derives G (next q n t U M r v))
 (use:forall J f,move G J f->forall x y,
 derives J (value (ren f p)(rn f n)(rn f t)(rn f U)(rn f L)(rn f r)(rn f u)x)->
 derives J (value (ren f q)(rn f n)(rn f t)(rn f U)(rn f M)(rn f r)(rn f v)y)->
 derives J (And (Eq x y)(Eq (rn f u)(rn f v)))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact a|];intros J f x m row.
 pose proof (m _ b) as b0;rewrite ArithmeticTypedSourceParallelContractum.next_rename in b0.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact b0|];intros K g y mv later.
 pose (fg:=fun i=>g(f i)). pose (both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 pose proof (mv _ row) as first;rewrite ArithmeticTypedSourceParallelContractum.next_value_rename in first.
 rewrite compose in first,later;repeat rewrite ArithmeticEquality.rename_term_comp in first,later.
 change (derives K (value (ren fg p)(rn fg n)(rn fg t)(rn fg U)(rn fg L)(rn fg r)(rn fg u)(rn g x))) in first.
 change (derives K (value (ren fg q)(rn fg n)(rn fg t)(rn fg U)(rn fg M)(rn fg r)(rn fg v)y)) in later.
 pose proof (both _ mp) as pm;rewrite ArithmeticParallelPassObservation.frame_rename in pm.
 pose proof (both _ mq) as qm;rewrite ArithmeticParallelPassObservation.frame_rename in qm.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact (use K fg both (rn g x) y first later (values _ _ _ _ _ _ _ _ _ _ _ _ _ pm qm first later)).
Defined.
Definition ends G p q n t U r L M u v (mp:derives G (frame p))(mq:derives G (frame q))
 (a:derives G (next p n t U L r u))(b:derives G (next q n t U M r v)):derives G (Eq u v).
Proof. eapply (at_rows _ _ _ _ _ _ _ _ _ _ _ _ mp mq a b);intros J f m x y first later same;exact (and_right _ _ _ same). Defined.
Definition both G p q n t B U r L C M D u z v V (mp:derives G (frame p))(mq:derives G (frame q))
 (subject:derives G (next p n t U L r u))(classifier:derives G (next p n B U C r z))
 (subject':derives G (next q n t U M r v))(classifier':derives G (next q n B U D r V)):
 derives G (And (Eq u v)(Eq z V)).
Proof. apply and_intro;[exact (ends _ _ _ _ _ _ _ _ _ _ _ mp mq subject subject')|exact (ends _ _ _ _ _ _ _ _ _ _ _ mp mq classifier classifier')]. Defined.
Definition beta G e a b c r d i k w p wa wc wt wx v q j h u z q' L M u' z'
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (mq:derives G (frame q'))(body:derives G (next q' (p 2)(wt 7)(wx 7)L(p 12)u'))(cls:derives G (next q'(p 2)(wc 7)(wx 7)M(p 12)z')):
 derives G (And (Eq u u')(Eq z z')).
Proof.
 destruct obs as [base guard digit ready s t];eapply (both G (shared v q) q');[eapply ArithmeticTypedSourceParallelContractum.shared_model;exact ready|exact mq|
 exact (and_right _ _ _ s)|exact (and_right _ _ _ t)|exact body|exact cls].
Defined.
Definition application G b e mid stop r d h C p w s mode v q j k u z q' L M u' z'
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (mq:derives G (frame q'))(body:derives G (next q'(p 0)(ArithmeticTypedSourceParallelEntries.subject mode w)(w 2)L(w 15)u'))
 (cls:derives G (next q'(p 0)(w 11)(w 2)M(w 15)z')):derives G (And (Eq u u')(Eq z z')).
Proof.
 destruct obs as [base kids digit ready su co];eapply (both G (shared v q) q');[eapply ArithmeticTypedSourceParallelContractum.shared_model;exact ready|exact mq|
 exact (and_right _ _ _ su)|exact (and_right _ _ _ co)|exact body|exact cls].
Defined.
End ArithmeticFusedSymbolicHistoryAlignment.
Print Assumptions ArithmeticFusedSymbolicHistoryAlignment.at_rows.
Print Assumptions ArithmeticFusedSymbolicHistoryAlignment.beta.
Print Assumptions ArithmeticFusedSymbolicHistoryAlignment.application.
