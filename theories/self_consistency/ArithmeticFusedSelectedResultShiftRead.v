(** If the shifted input of a completed read is normal, it is also the
    actual shift of that read's output. The output need only be typed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFusedZeroSelection ArithmeticTypingShiftSetup ArithmeticTypingShiftTransport
 ArithmeticReadbackScopeSyntax ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypedSourceWeakening ArithmeticSelectedStampPrefixSupply ArithmeticModelCarrier
 ArithmeticNormalReadIdentity ArithmeticFactTransport ArithmeticFusedPathDeclarationSquareRows.
Module ArithmeticFusedSelectedResultShiftRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module S:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source. Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation op F k t y:=(fact(S.shift_table F)(Succ(S.shift_bound F))Shift[k;t;y]).
Local Ltac lift m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition identity G P Q n t d u (mp:derives G(models P))(mq:derives G(models Q))(normal:derives G(nf P n t))(reading:derives G(rd Q n t d u)):derives G(Eq t u).
Proof.
 pose(W:=ArithmeticFusedZeroSelection.sum[syntax_bound P;normal_bound P;syntax_bound Q;normal_bound Q]).
 eapply(ArithmeticSourceModelWitnesses.with_model G W);intros J f R N T A m _ _ _ _ mz;pose(K:=ArithmeticTypedModelSyntax.instance(rn f W)R N T A).
 assert(include0:forall V,derives G(models V)->derives G(Le(syntax_bound V)W)->derives G(Le(normal_bound V)W)->derives J(inc(rename_parameters f V)K)).
 {intros V md b c;apply and_intro;[lift m md ArithmeticTypedSourceTransfer.models_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mz|apply and_intro]];eapply transitive;[exact(m _ b)|apply ArithmeticTypedModelSyntax.syntax_cover|exact(m _ c)|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose(l:=include0 P mp ltac:(unfold W;ArithmeticFusedZeroSelection.pick)ltac:(unfold W;ArithmeticFusedZeroSelection.pick)).
 pose(r:=include0 Q mq ltac:(unfold W;ArithmeticFusedZeroSelection.pick)ltac:(unfold W;ArithmeticFusedZeroSelection.pick)).
 eapply(ArithmeticNormalReadIdentity.readback_identity J true _ _ _ _ (rn f n)(rn f t)(rn f d)(rn f u)(normal_model _ _ mz)).
 - eapply(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f P)K ArithmeticNormalizedProgram.Normal _ l);lift m normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - eapply(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f Q)K ArithmeticNormalizedProgram.ReadN _ r);lift m reading ArithmeticTypedSourcePackets.read_rename.
Qed.
Definition at_frame G F P n D t d y U B result (M:derives G(S.conditions F))(N:derives G(models P))
 (value:derives G(ty(src F)n D y U))(read:derives G(rd(src F)n t d y))(normal:derives G(nf P(Succ n) B))(old:derives G(op F Zero t B))
 (go:forall J f,mv G J f->wit J Shift[Zero;rn f y;rn f B]->derives J(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact(ArithmeticTypingShiftCarrier.subject_shift G F n D y U Zero M(zero _ _)value)|].
 match goal with |-derives (?V::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G V);pose(J:=V::K);pose(action:=and_right _ _ _ (and_right _ _ _ (here K V)))end.
 pose(Z:=S.rename_parameters Datatypes.S F);pose proof(m _ M)as mm;rewrite S.conditions_rename in mm.
 pose(p:=ArithmeticTypingShiftTransport.readback_transport J ArithmeticReadbackScopeSyntax.NormalRead Z(rn Datatypes.S n)Zero(rn Datatypes.S t)(rn Datatypes.S d)(rn Datatypes.S y)(rn Datatypes.S B)(Var 0)
 mm(zero _ _)ltac:(lift m read ArithmeticTypedSourcePackets.read_rename)ltac:(lift m old fact_rename)action).
 assert(md:derives J(models(dst Z)))by(apply and_intro;[exact(S.target_original _ _ mm)|exact(S.target_auxiliary _ _ mm)]).
 pose(eq0:=identity J(rename_parameters Datatypes.S P)(dst Z)(Succ(rn Datatypes.S n))(rn Datatypes.S B)(rn Datatypes.S d)(Var 0)
 ltac:(lift m N ArithmeticTypedSourceTransfer.models_rename)md ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)p).
 eapply(go J Datatypes.S m);exists(S.shift_bound Z),(S.shift_table Z);split;[exact(S.shift_original _ _ mm)|].
 eapply ArithmeticFactTransport.transport;[|exact action];repeat first[split|apply eq_reflexivity|apply symmetry;exact eq0|exact tt].
Qed.
Theorem normal_image G Q P n D t d y U B result (M:derives G(conditions Q))(N:derives G(models P))(value:derives G(ty Q n D y U))
 (read:derives G(rd Q n t d y))(normal:derives G(nf P(Succ n)B))(original:wit G Shift[Zero;t;B])
 (go:forall J f,mv G J f->wit J Shift[Zero;rn f y;rn f B]->derives J(rename_formula f result)):derives G result.
Proof.
 destruct original as [W [R [mr action]]]. pose(Z:=ArithmeticFusedZeroSelection.sum[syntax_bound Q;normal_bound Q;W]).
 eapply(ArithmeticSelectedStampPrefixSupply.shift G Z result);intros J f F m cap mf.
 assert(incl:derives J(inc(rename_parameters f Q)(src F))).
 {apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m M conditions_rename|apply and_intro;[apply and_intro;[exact(S.source_original _ _ mf)|exact(S.source_auxiliary _ _ mf)]|apply and_intro]].
 - change(derives J(Le(rn f(syntax_bound Q))(S.src_bound F)));rewrite cap;apply(m(Le(syntax_bound Q)Z));unfold Z;ArithmeticFusedZeroSelection.pick.
 - change(derives J(Le(rn f(normal_bound Q))(S.src_bound F)));rewrite cap;apply(m(Le(normal_bound Q)Z));unfold Z;ArithmeticFusedZeroSelection.pick. }
 assert(raw:derives J(op F Zero(rn f t)(rn f B))).
 {eapply ArithmeticTypingShiftOperations.old_shift_fact;[exact mf|];eapply(ArithmeticModelCarrier.original_fact J(rn f W)(S.src_bound F)(rn f R)(S.src_original F)Shift);[rewrite cap;apply(m(Le W Z));unfold Z;ArithmeticFusedZeroSelection.pick|lift m mr model_rename|exact(S.source_original _ _ mf)|lift m action fact_rename]. }
 refine(at_frame J F(rename_parameters f P)(rn f n)(rn f D)(rn f t)(rn f d)(rn f y)(rn f U)(rn f B)(rename_formula f result)mf ltac:(lift m N ArithmeticTypedSourceTransfer.models_rename)_ _ ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)raw _).
 - eapply(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f Q)(src F)ArithmeticNormalizedProgram.Typing _ incl);lift m value ArithmeticTypedEnvironmentSyntax.typing_rename.
 - eapply(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f Q)(src F)ArithmeticNormalizedProgram.ReadN _ incl);lift m read ArithmeticTypedSourcePackets.read_rename.
 - intros K g more sh;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in sh;exact(go K _ (join _ _ _ _ _ m more)sh).
Qed.
End ArithmeticFusedSelectedResultShiftRead.
Print Assumptions ArithmeticFusedSelectedResultShiftRead.normal_image.
