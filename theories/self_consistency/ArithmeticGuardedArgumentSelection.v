(** Every table for a guarded source substitution can be chosen in EA.
    The size used for both calls depends only on the source and its terms. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticGuardedArgumentCarriers ArithmeticGuardedArgumentEndpoint ArithmeticTypedSingleModelLimits ArithmeticSingleModelSelection
 ArithmeticSourceModelWitnesses ArithmeticTypedSingleSetup ArithmeticTypedModelSyntax ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum
 ArithmeticSourceTypedEndpoint ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFusedZeroSelection ArithmeticFusedRankOneBeta ArithmeticTypedLiftModelLimits ArithmeticTypedLiftModelActions ArithmeticTypedLiftSetup ArithmeticIdentityReplaceSetup ArithmeticGuardedArgumentBounds.
Module ArithmeticGuardedArgumentSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation goal:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation input:=ArithmeticGuardedArgumentEndpoint.input.
Local Abbreviation reserve:=ArithmeticGuardedArgumentCarriers.reserve.
Local Abbreviation budget:=ArithmeticGuardedArgumentCarriers.budget.
Local Abbreviation ins:=ArithmeticTypedSingleModelLimits.instance.
Definition size P n D A t C U c:=budget (ins P Zero Zero Zero Zero Zero Zero Zero (fun _=>Zero)) n D A t C U c.
Lemma independent P n D A t C U c R V IR IV IT IU IA a:budget (ins P R V IR IV IT IU IA a) n D A t C U c=size P n D A t C U c.
Proof. apply ArithmeticGuardedArgumentBounds.independent. Qed.
Lemma instance_rename P R N IR IV IT IU IA a f:ArithmeticTypedSingleSetup.rename_parameters f (ins P R N IR IV IT IU IA a)=
 ins (rename_parameters f P)(rn f R)(rn f N)(rn f IR)(rn f IV)(rn f IT)(rn f IU)(rn f IA)(fun i=>rn f (a i)).
Proof.
 change (ArithmeticTypedSingleSetup.TypedSingleParameters
 (ArithmeticTypedLiftSetup.rename_parameters f (ArithmeticTypedLiftModelLimits.instance P (ArithmeticTypedSingleModelLimits.template P) a))
 (ArithmeticIdentityReplaceSetup.rename_parameters f (ArithmeticTypedSingleModelLimits.identity_instance P IR IV IT IU IA)) (rn f R)(rn f N)
 = ins (rename_parameters f P)(rn f R)(rn f N)(rn f IR)(rn f IV)(rn f IT)(rn f IU)(rn f IA)(fun i=>rn f (a i))).
 rewrite ArithmeticTypedLiftModelActions.instance_rename,ArithmeticTypedSingleModelLimits.template_rename,ArithmeticTypedSingleModelLimits.identity_instance_rename;reflexivity. Qed.
Lemma size_ren P n D A t C U c f:rn f (size P n D A t C U c)=size (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f t)(rn f C)(rn f U)(rn f c).
Proof. unfold size;rewrite ArithmeticGuardedArgumentCarriers.budget_ren,instance_rename;reflexivity. Qed.
Definition funded N w:=And (Le w (syntax_bound N))(And (Le w (worker_bound N))(Le w (normal_bound N))).
Lemma funded_ren N w f:rename_formula f (funded N w)=funded (rename_parameters f N)(rn f w).
Proof. reflexivity. Qed.
Definition spend G H N n D A t C U c (F:derives G (funded N (budget H n D A t C U c))):derives G (reserve H N n D A t C U c).
Proof.
 unfold reserve,ArithmeticFusedRankOneBeta.room;repeat apply and_intro;
 first [eapply transitive;[|exact (and_left _ _ _ F)]|eapply transitive;[|exact (and_left _ _ _ (and_right _ _ _ F))]|eapply transitive;[|exact (and_right _ _ _ (and_right _ _ _ F))]];unfold budget;ArithmeticFusedZeroSelection.pick.
Qed.
Theorem at_destination G P N q n D A U a av t C c L K r u z
 (M:derives G (conditions P))(O:derives G (conditions N))(Q:derives G (frm q))
 (F:derives G (funded N (size P n D A t C U c)))(I:derives G (input P n D A U a av t C c))
 (T:derives G (next q n t U L r u))(B:derives G (next q n C U K r z)):derives G (goal N n D u z c).
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P);[exact M|];intros J f R V IR IV IT IU IA s mv mh.
 pose proof (mv _ F) as ff;rewrite funded_ren,size_ren in ff.
 pose proof (mv _ I) as ii;rewrite ArithmeticGuardedArgumentEndpoint.input_ren in ii.
 pose proof (mv _ T) as tt;rewrite ArithmeticTypedSourceParallelContractum.next_rename in tt.
 pose proof (mv _ B) as bb;rewrite ArithmeticTypedSourceParallelContractum.next_rename in bb.
 pose proof (mv _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq.
 pose proof (mv _ O) as oo;rewrite conditions_rename in oo;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 eapply ArithmeticGuardedArgumentEndpoint.run;[exact mh|exact oo|exact qq|apply spend;rewrite independent;exact ff|exact ii|exact tt|exact bb].
Qed.
Theorem select G P q n D A U a av t C c L K r u z X
 (M:derives G (conditions P))(Q:derives G (frm q))(I:derives G (input P n D A U a av t C c))
 (T:derives G (next q n t U L r u))(B:derives G (next q n C U K r z))
 (use:forall J f N,ext G J f->derives J (conditions N)->derives J (goal N (rn f n)(rn f D)(rn f u)(rn f z)(rn f c))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (size P n D A t C U c) X);intros J f R V H I0 mv _ _ _ _ ok.
 eapply (use J f _ mv ok);eapply at_destination.
 - pose proof (mv _ M) as mm;rewrite conditions_rename in mm;exact mm.
 - exact ok.
 - pose proof (mv _ Q) as qq;rewrite ArithmeticParallelPassObservation.frame_rename in qq;exact qq.
 - rewrite <-size_ren;apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply and_intro;[apply reflexive|apply ArithmeticTypedModelSyntax.normal_cover]].
 - pose proof (mv _ I) as ii;rewrite ArithmeticGuardedArgumentEndpoint.input_ren in ii;exact ii.
 - pose proof (mv _ T) as tt;rewrite ArithmeticTypedSourceParallelContractum.next_rename in tt;exact tt.
 - pose proof (mv _ B) as bb;rewrite ArithmeticTypedSourceParallelContractum.next_rename in bb;exact bb.
Qed.
End ArithmeticGuardedArgumentSelection.
Print Assumptions ArithmeticGuardedArgumentSelection.at_destination.
Print Assumptions ArithmeticGuardedArgumentSelection.select.
