(** When the internal operator's normalized argument is a non-lambda,
    ordinary substitution into its normalized codomain is already normal.
    Construct the actual raw result, checker and zero-round history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedModelSyntax ArithmeticNormalCarrier ArithmeticReadbackNormalTransport ArithmeticFusedZeroSelection ArithmeticDevelopedNeutralRows ArithmeticTermTowerBounds
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticWorkerBodyParallelProgram
 ArithmeticNormalHistoryConstructors ArithmeticLambdaWorkerProfile ArithmeticCapturedBinderRows ArithmeticAuxiliaryTypingConstructors ArithmeticCapturedBetaEndpoint.
Module ArithmeticDevelopedAtomicContractum.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition observed G P n t d u X (mp:derives G(conditions P))(rd:derives G(read P n t d u))
 (go:forall J f K,mv G J f->derives J(conditions K)->derives J(nf K(rn f n)(rn f u))->derives J(rename_formula f X)):derives G X.
Proof.
 pose(B:=sum[syntax_bound P;ArithmeticNormalCarrier.limit(normal_bound P)]).
 eapply(ArithmeticSourceModelWitnesses.with_model G B);intros J f R N T A m _ _ _ _ mk.
 pose(K:=ArithmeticTypedModelSyntax.instance(rn f B)R N T A);pose(P1:=rename_parameters f P).
 pose proof(m _ mp)as mp1;rewrite conditions_rename in mp1.
 apply(go J f K m mk);eapply(ArithmeticReadbackNormalTransport.readback_normal J true(normal_bound P1)(normal_bound K)(syntax_bound P1)(syntax_bound K)
 (syntax_table P1)(syntax_table K)(normal_table P1)(normal_table K)(rn f n)(rn f t)(rn f d)(rn f u)).
 - eapply transitive;[apply(m(Le(syntax_bound P)B));unfold B;ArithmeticFusedZeroSelection.pick|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];pose proof(m (Le(ArithmeticNormalCarrier.limit(normal_bound P))B)ltac:(unfold B;ArithmeticFusedZeroSelection.pick))as cost;cbn [rename_formula]in cost;rewrite ArithmeticNormalCarrier.limit_rename in cost;exact cost.
 - exact(original_model _ _ mp1).
 - exact(original_model _ _ mk).
 - exact(normal_model _ _ mp1).
 - exact(normal_model _ _ mk).
 - lift m rd ArithmeticTypedSourcePackets.read_rename.
Qed.
Definition curve K H (i:nat):=nth i[syntax_bound K;syntax_table K;syntax_bound K;normal_table K;normal_bound K;H;syntax_table K;Succ(syntax_bound K)]Zero.
Definition result G n a b X:=forall J f P q z,mv G J f->derives J(conditions P)->derives J(fr q)->derives J(nf P(rn f n)z)->
 derives J(next q(rn f n)(rn f b)(rn f a)z Zero z)->derives J(rename_formula f X).
Definition singleton G P K n a b z X (mp:derives G(conditions P))(mk:derives G(conditions K))(nz:derives G(nf P n z))
 (op:derives G(fact(syntax_table K)(Succ(syntax_bound K))Substitute[Zero;a;b;z]))(go:result G n a b X):derives G X.
Proof.
 eapply ex_elim;[exact(ArithmeticWorkerBodyParallelProgram.exists_model G(syntax_bound K)(syntax_table K)(Succ(syntax_bound K))(normal_table K)(Succ(normal_bound K)))|].
 match goal with |-derives (?E::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G E);pose(st:=and_right _ _ _ (here C E))end.
 pose(K1:=rename_parameters S K);pose(q:=curve K1(Var 0));pose proof(m _ mk)as mk1;rewrite conditions_rename in mk1.
 pose(bz:=ArithmeticAuxiliaryTypingConstructors.external_field G _ _ _ Substitute[Zero;a;b;z]3(reflexive _ _)op).
 eapply(go _ S(rename_parameters S P)q(rn S z)m);[lift m mp conditions_rename| |lift m nz ArithmeticHereditaryNormalSyntax.normal_rename|].
 - apply and_intro;[exact(original_model _ _ mk1)|apply and_intro;[exact(normal_model _ _ mk1)|exact st]].
 - eapply(ArithmeticTypedSourceParallelContractum.next_intro _ q(rn S n)(rn S b)(rn S a)(rn S z)Zero(rn S z)(rn S z));[exact(m _ bz)|apply ArithmeticNormalHistoryConstructors.singleton_digit;exact(m _ bz)|lift m op fact_rename|].
   eapply ArithmeticLambdaWorkerProfile.prefix_value;apply ArithmeticNormalHistoryConstructors.singleton;exact(m _ bz).
Qed.
Definition from_normals G P Q n a b X (mp:derives G(conditions P))(mq:derives G(conditions Q))(na:derives G(nf P n a))(nb:derives G(nf Q(Succ n)b))
 (nl:derives G(Not(lam a)))(go:result G n a b X):derives G X.
Proof.
 pose(v:=sum[n;a;b]). eapply(ArithmeticSourceModelWitnesses.with_model G(it 306 v));intros J f R N T A m _ _ _ _ mk;rewrite ArithmeticTermTowerBounds.iterate_rename in mk.
 pose(K:=ArithmeticTypedModelSyntax.instance(it 306(rn f v))R N T A).
 eapply(ArithmeticDevelopedNeutralRows.fixed J K(rename_parameters f Q)(rename_parameters f P)(rn f v)(rn f n)Zero(rn f a)(rn f b)_ mk
 ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m nb ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(pose proof(m _ nl)as h;unfold Not in h;cbn [rename_formula]in h;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in h;exact h)(zero _ _)).
 - apply(m(Le n v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le a v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le b v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply ArithmeticTypedModelSyntax.syntax_cover.
 - apply ArithmeticTypedModelSyntax.normal_cover.
 - intros Y g z d more row0;rewrite ArithmeticDomainSyntax.rename_formula_comp;cbn [rename_term]in row0;repeat rewrite rename_term_comp in row0.
   pose(K1:=rename_parameters g K);pose(fg:=fun j=>g(f j));pose(mg:=join _ _ _ _ _ m more).
   pose(ms:=more _ mk);rewrite conditions_rename in ms.
   eapply(observed Y K1(rn fg n)z d z _ ms(and_right _ _ _ row0));intros E l O after mo nz;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof(after _ (and_left _ _ _ row0))as op;rewrite fact_rename in op;cbn [map rename_term]in op;repeat rewrite rename_term_comp in op.
   pose(h:=join _ _ _ _ _ mg after);pose(ff:=fun j=>l(fg j)).
   eapply(singleton E O(rename_parameters l K1)(rn ff n)(rn ff a)(rn ff b)(rn l z)_ mo ltac:(lift after ms conditions_rename));[rewrite rename_term_comp in nz;exact nz|exact op|].
   intros C w S0 q z0 end0 m0 fq nz0 k;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in nz0;repeat rewrite rename_term_comp in k.
   exact(go C _ S0 q z0(join _ _ _ _ _ h end0)m0 fq nz0 k).
Qed.
Theorem from_reads G PA PB n ar br ha hb na nb X (ma:derives G(conditions PA))(mb:derives G(conditions PB))(a:derives G(read PA n ar ha na))
 (b:derives G(read PB(Succ n)br hb nb))(head:derives G(Not(lam na)))(go:result G n na nb X):derives G X.
Proof.
 eapply(observed G PA n ar ha na X ma a);intros J f P m mp n0.
 eapply(observed J(rename_parameters f PB)(Succ(rn f n))(rn f br)(rn f hb)(rn f nb)_ ltac:(lift m mb conditions_rename)ltac:(lift m b ArithmeticTypedSourcePackets.read_rename)).
 intros L g Q more mq n1;rewrite ArithmeticDomainSyntax.rename_formula_comp;cbn [rename_term]in n1;repeat rewrite rename_term_comp in n1.
 pose(mg:=join _ _ _ _ _ m more);pose(fg:=fun j=>g(f j)).
 eapply(from_normals L(rename_parameters g P)Q(rn fg n)(rn fg na)(rn fg nb)_ ltac:(lift more mp conditions_rename)mq
 ltac:(pose proof(more _ n0)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,!rename_term_comp in z;exact z)n1
 ltac:(pose proof(mg _ head)as z;unfold Not in z;cbn [rename_formula]in z;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in z;exact z)).
 intros E l K q z later mk fq nz hist;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in nz;repeat rewrite rename_term_comp in hist.
 exact(go E _ K q z(join _ _ _ _ _ mg later)mk fq nz hist).
Qed.
End ArithmeticDevelopedAtomicContractum.
Print Assumptions ArithmeticDevelopedAtomicContractum.from_reads.
