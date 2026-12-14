(** Reconstruct the hidden classifier of an application-headed operator.
    Follow the history of the substitution of its two normal children, then
    push the resulting reading through the original application result prefix.
    This direction does not consume a reading of the hidden result classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticDevelopedReadbackAgreement ArithmeticDevelopedClassifierPrefix ArithmeticDevelopedStandardForward ArithmeticSourceSubstitutionRawReadback ArithmeticFusedPathDeclarationSquare
 ArithmeticSubstitutionInterchangeConstruction ArithmeticNeutralInterchangeSquare ArithmeticSubstitutionInterchangeModelBounds ArithmeticFusedPathDeclarationReadCut ArithmeticProjectedRawInput
 ArithmeticSubstitutionCrossModel ArithmeticGuardedSubstitutionSweep.
Module ArithmeticDevelopedApplicationResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation result:=ArithmeticDevelopedStandardForward.result.
Local Abbreviation raw W R k u X V:=(fact R(Succ W)Substitute[k;u;X;V]). Local Abbreviation model0 W R:=(model W R(Succ W)).
Local Abbreviation diagram:=ArithmeticFusedPathDeclarationSquare.diagram.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let b:=constr:(and_right _ _ _ h)in field b].
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Definition total G PA PB Z q W R n ar br na nb ha hb total0 value rounds L X
 (ma:derives G(conditions PA))(mb:derives G(conditions PB))(mz:derives G(conditions Z))(frame:derives G(fr q))
 (a:derives G(read PA n ar ha na))(b:derives G(read PB(Succ n)br hb nb))(mr:derives G(model0 W R))(sub:derives G(raw W R Zero ar br total0))
 (norm:derives G(nf Z n value))(walk:derives G(next q n nb na L rounds value))(go:result G n total0 value X):derives G X.
Proof.
 eapply(ArithmeticDevelopedReadbackAgreement.together G PA PB Zero X ma mb);intros J f K m mk ia ib _.
 pose(p:=fun j:nat=>nth j[rn f W;rn f R;Zero;Zero;rn f n;rn f ar;rn f na;rn f br;rn f nb;rn f total0;Zero;rn f hb;rn f ha]Zero).
 assert(data:derives J(ArithmeticSourceSubstitutionRawReadback.raw K p)).
 {apply and_intro;[exact mk|apply and_intro;[lift m mr model_rename|apply and_intro;[lift m sub fact_rename|apply and_intro]]].
 - exact(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f PB)K ArithmeticNormalizedProgram.ReadN _ ib ltac:(lift m b ArithmeticTypedSourcePackets.read_rename)).
 - exact(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f PA)K ArithmeticNormalizedProgram.ReadN _ ia ltac:(lift m a ArithmeticTypedSourcePackets.read_rename)). }
 pose(pkg:=ArithmeticSourceSubstitutionRawReadback.original J K p(ren f q)(rename_parameters f Z)(rn f value)(rn f rounds)(rn f L)data
 ltac:(lift m frame ArithmeticParallelPassObservation.frame_rename)ltac:(lift m mz conditions_rename)ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift m walk ArithmeticTypedSourceParallelContractum.next_rename)).
 eapply(ArithmeticDevelopedClassifierPrefix.unpack J _ (rn f n)(rn f total0)(rn f value)_ pkg).
 intros H g P d more mp rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 exact(go _ _ P d(join _ _ _ _ _ m more)mp rd).
Qed.
Definition interchanged G PA PB Z q W R n k u a B x ar br ur total0 na nb ha hb value rounds L X
 (ma:derives G(conditions PA))(mb:derives G(conditions PB))(mz:derives G(conditions Z))(frame:derives G(fr q))
 (a0:derives G(read PA n ar ha na))(b0:derives G(read PB(Succ n)br hb nb))(data:derives G(diagram W R n k u a B x ar br ur total0))
 (norm:derives G(nf Z n value))(walk:derives G(next q n nb na L rounds value))(go:result G n total0 value X):derives G X.
Proof.
 pose(i:=ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B x total0 br ar
 ltac:(field data)(zero G k)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)).
 eapply ex_elim;[exact i|]. match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(info:=and_right _ _ _ (here C F))end.
 pose(pair:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total0)info).
 eapply(total _ (rename_parameters S PA)(rename_parameters S PB)(rename_parameters S Z)(ren S q)_ (Var 0)(rn S n)(rn S ar)(rn S br)(rn S na)(rn S nb)(rn S ha)(rn S hb)
 (rn S total0)(rn S value)(rn S rounds)(rn S L)_ ltac:(lift m ma conditions_rename)ltac:(lift m mb conditions_rename)ltac:(lift m mz conditions_rename)
 ltac:(lift m frame ArithmeticParallelPassObservation.frame_rename)ltac:(lift m a0 ArithmeticTypedSourcePackets.read_rename)ltac:(lift m b0 ArithmeticTypedSourcePackets.read_rename)
 (and_left _ _ _ pair)(and_right _ _ _ pair)ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m walk ArithmeticTypedSourceParallelContractum.next_rename)).
 intros K g P d more mp rd;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 exact(go K _ P d(join _ _ _ _ _ m more)mp rd).
Qed.
Theorem hidden G Q PA PB Z q W R I M n k u a B x ar br ur total0 na nb ha hb h T Traw value rounds L X
 (mq:derives G(conditions Q))(ma:derives G(conditions PA))(mb:derives G(conditions PB))(mz:derives G(conditions Z))(frame:derives G(fr q))
 (source:derives G(read Q(Succ n)x h T))(a0:derives G(read PA n ar ha na))(b0:derives G(read PB(Succ n)br hb nb))
 (data:derives G(diagram W R n k u a B x ar br ur total0))(mi:derives G(model0 I M))(rt:derives G(raw I M k u T Traw))(st:sc G n Traw)
 (norm:derives G(nf Z n value))(walk:derives G(next q n nb na L rounds value))(go:result G n Traw value X):derives G X.
Proof.
 assert(su:sc G n u) by (exists W,R;split;field data).
 eapply(ArithmeticFusedPathDeclarationReadCut.named G Q n k u x h T W R I M total0 Traw X mq ltac:(field data)source su ltac:(field data)ltac:(field data)mi rt).
 intros J f A0 B0 C0 D0 U F H S i m chain fee path0.
 eapply(interchanged J(rename_parameters f PA)(rename_parameters f PB)(rename_parameters f Z)(ren f q)(rn f W)(rn f R)(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f x)
 (rn f ar)(rn f br)(rn f ur)(rn f total0)(rn f na)(rn f nb)(rn f ha)(rn f hb)(rn f value)(rn f rounds)(rn f L)_
 ltac:(lift m ma conditions_rename)ltac:(lift m mb conditions_rename)ltac:(lift m mz conditions_rename)ltac:(lift m frame ArithmeticParallelPassObservation.frame_rename)
 ltac:(lift m a0 ArithmeticTypedSourcePackets.read_rename)ltac:(lift m b0 ArithmeticTypedSourcePackets.read_rename)
 ltac:(lift m data ArithmeticFusedPathDeclarationSquare.diagram_ren)ltac:(lift m norm ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m walk ArithmeticTypedSourceParallelContractum.next_rename)).
 intros K g P d more mp rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 pose(merged:=join _ _ _ _ _ m more). pose proof(more _ path0)as path1;rewrite ArithmeticStandardProgram.fact_rename in path1;repeat rewrite rename_term_comp in path1.
 eapply(ArithmeticDevelopedStandardForward.along K P(rn g A0)(rn g B0)(rn g C0)(rn g D0)(rn g U)(rn g F)(rn g H)(rn g S)_ _ d _ (rn g i)_ _ mp rd
 ltac:(lift more chain ArithmeticStandardChainSyntax.chain_rename)path1(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ merged st)).
 intros Y l Z0 e after mz0 out;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in out.
 exact(go Y _ Z0 e(join _ _ _ _ _ merged after)mz0 out).
Qed.
End ArithmeticDevelopedApplicationResult.
Print Assumptions ArithmeticDevelopedApplicationResult.hidden.
