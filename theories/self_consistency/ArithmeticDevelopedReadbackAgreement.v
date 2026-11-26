(** Compare independently allocated readbacks at the same term and form
    products of normal components in an explicitly large enough checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer
 ArithmeticCheckerProgram ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFusedZeroSelection ArithmeticNormalizedProgram ArithmeticNormalConstructors ArithmeticBinaryConstructors ArithmeticReadbackFunctionality
 ArithmeticDevelopedReadbackSupply ArithmeticCallSyntax.
Module ArithmeticDevelopedReadbackAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation read:=ArithmeticDevelopedReadbackSupply.reading. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation pi:=(ArithmeticCheckerProgram.binary TPi). Local Abbreviation call:=ArithmeticNormalizedProgram.query.
Local Ltac lift m H law:=let h:=fresh in pose proof (m _ H) as h;rewrite law in h;exact h.
Definition together G P Q x Z (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (go:forall J f K,mv G J f->derives J(conditions K)->derives J(inc(rename_parameters f P)K)->derives J(inc(rename_parameters f Q)K)->
 derives J(Le(rn f x)(normal_bound K))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(B:=ArithmeticFusedZeroSelection.sum [syntax_bound P;normal_bound P;syntax_bound Q;normal_bound Q;x]).
 eapply (ArithmeticSourceModelWitnesses.with_model G B);intros J f R N T A m _ _ _ _ models.
 pose(K:=ArithmeticTypedModelSyntax.instance (rn f B) R N T A).
 assert(sr:derives J(Le(rn f B)(syntax_bound K))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(nr:derives J(Le(rn f B)(normal_bound K))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(i:forall U,derives G(conditions U)->derives G(Le(syntax_bound U)B)->derives G(Le(normal_bound U)B)->derives J(inc(rename_parameters f U)K)).
 { intros U mu s n;apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m mu conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact models|apply and_intro]];
   eapply transitive;[exact (m _ s)|exact sr|exact (m _ n)|exact nr]. }
 eapply (go J f K m models);[apply i;[exact mp| |]|apply i;[exact mq| |]|eapply transitive;[apply (m (Le x B))|exact nr]];unfold B;ArithmeticFusedZeroSelection.pick.
Qed.
Theorem agree G P Q b n t d e u v (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (l:derives G(read P b n t d u))(r:derives G(read Q b n t e v)):derives G(Eq u v).
Proof.
 eapply (together G P Q Zero _ mp mq);intros J f K m mk ip iq _.
 eapply (ArithmeticReadbackFunctionality.readback_unique J b (normal_bound K)(syntax_bound K)(syntax_table K)(normal_table K)(rn f n)(rn f t)(rn f d)(rn f e));
 [exact (original_model _ _ mk)|exact (normal_model _ _ mk)|eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ip|lift m l ArithmeticDevelopedReadbackSupply.reading_ren]|
 eapply ArithmeticTypedSourceTransfer.auxiliary;[exact iq|lift m r ArithmeticDevelopedReadbackSupply.reading_ren]].
Qed.
Definition product G P Q n a b Z (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (na:derives G(nf P n a))(nb:derives G(nf Q (Succ n)b))(go:forall J f K,mv G J f->derives J(conditions K)->
 derives J(nf K (rn f n)(pi(rn f a)(rn f b)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(x:=Add(call ArithmeticNormalizedProgram.AtomicNormal [n;pi a b])(call ArithmeticNormalizedProgram.Normal [n;pi a b])).
 eapply (together G P Q x _ mp mq);intros J f K m mk ip iq room.
 unfold x,ArithmeticNormalizedProgram.query in room;cbn [rename_term] in room;rewrite !ArithmeticCallSyntax.invoke_rename in room;cbn [map] in room;rewrite ArithmeticBinaryConstructors.binary_rename in room.
 eapply (go J f K m mk);eapply ArithmeticNormalConstructors.atomic;[exact (normal_model _ _ mk)| |eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact room]].
 eapply (ArithmeticNormalConstructors.node J ArithmeticBinaryConstructors.PiNode);[exact(normal_model _ _ mk)| | |eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room]].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact ip|lift m na ArithmeticHereditaryNormalSyntax.normal_rename].
 - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact iq|lift m nb ArithmeticHereditaryNormalSyntax.normal_rename].
Qed.
End ArithmeticDevelopedReadbackAgreement.
Print Assumptions ArithmeticDevelopedReadbackAgreement.agree.
Print Assumptions ArithmeticDevelopedReadbackAgreement.product.
