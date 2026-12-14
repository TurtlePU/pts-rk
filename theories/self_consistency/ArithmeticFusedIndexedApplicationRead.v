(** Compute the dependent classifier in the small observation table of the
    physical prefix. The argument and open codomain are the actual frozen
    replacements, including the environment chosen under the source binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticJointApplicationAssembly
 ArithmeticJointStructuralCases ArithmeticScopeCarrier ArithmeticNormalReadIdentity ArithmeticTypingNormality ArithmeticFusedZeroHead
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameLift
 ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroApplicationClosure ArithmeticLiftedEnvironmentSyntax ArithmeticBinaryConstructors
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryNaturalityResult
 ArithmeticFusedReentryCarrier ArithmeticFusedFutureObserverChoice ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection
 ArithmeticFusedCapturedNumerics ArithmeticFusedFutureFrameEntries.
Module ArithmeticFusedIndexedApplicationRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module N:=ArithmeticElementaryNaturalityResult.ArithmeticElementaryNaturalityResult.
Module C:=ArithmeticFusedReentryCarrier.ArithmeticFusedReentryCarrier.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation read:=ArithmeticFusedZeroTypedApplication.read.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation lift:=ArithmeticLiftedEnvironmentSyntax.lifted.
Local Abbreviation cap:=ArithmeticFusedZeroApplicationClosure.capacity.
Definition funding G s R T W I (x:=ArithmeticFusedCapturedNumerics.carrier s) :
 derives G (Le (cap (ArithmeticTypedModelSyntax.instance (C.terminal x) R T W I)) (Q.src_bound (ArithmeticFusedFutureFrameEntries.target s))).
Proof. eapply transitive with (t:=C.target x);[unfold C.target;ArithmeticFusedZeroSelection.pick|apply ArithmeticFusedFutureObserverChoice.reentry_input]. Defined.
Definition computed q n u B V:=N.result (Q.src_bound q) (Q.src_original q) (Q.src_bound q) (Q.src_aux q) n u B V.
Lemma computed_ren q n u B V f:rename_formula f (computed q n u B V)=
 computed (Q.rename_parameters f q) (rename_term f n) (rename_term f u) (rename_term f B) (rename_term f V).
Proof. apply N.result_rename. Qed.
Definition args size syntax aux n k E Y B u s T Z U V c (i:nat):=match i with
 |0=>n|1=>k|2=>E|3=>Y|4=>B|5=>u|6=>s|7=>T|8=>Z|9=>U|10=>V|11=>c
 |15|17=>size|16=>syntax|18=>aux|_=>Zero end.
Definition scope_head G P H n D t T (old:derives G (typing P n D t T))
 (room:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound P) (syntax_bound P))) (syntax_bound H))):
 derives G (Le (invoke Scope [n;t]) (syntax_bound H)).
Proof.
 eapply ArithmeticScopeCarrier.head_bound;[exact room| |].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;D;t;T] 0 old)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ _ [n;D;t;T] 2 old)|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition at_models G F0 size syntax aux (v z:nat->term) k C0 f u A B b X s c du un T Z U V
 (O:=F.origin F0) (H:=F.terminal F0) (n:=v 12) (D:=v 13) (E:=v 14)
 (ready:M.ready G F0) (sm:derives G (model size syntax (Succ size)))
 (nm:derives G (ArithmeticNormalizedFacts.model size syntax (Succ size) aux (Succ size)))
 (budget:derives G (Le (cap H) size)) (state:derives G (F.state F0 v k C0))
 (child:derives G (L.at_child F0 z k C0 A n D E X))
 (head:derives G (typing O k C0 f (pi A B)))
 (arg:derives G (typing O k C0 u A)) (cod:derives G (typing O (Succ k) (ext C0 A) B (unary TSort b)))
 (normal:derives G (nf H k (app f u))) (ru:derives G (read O k u du un))
 (sub:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Substitute [Zero;un;B;s]))
 (rs:derives G (read O k s c T)) (rb:derives G (replaced H Zero (Succ n) (lift (z 12)) B Z))
 (ra:derives G (replaced H Zero n E u U)) (rt:derives G (replaced H Zero n E T V)):
 derives G (N.result size syntax size aux n U Z V).
Proof.
 pose proof (ready M.terminal_model) as mh. pose proof (ready M.origin_model) as mo.
 pose proof (ready M.source_syntax) as sx. pose proof (ready M.source_normal) as nx.
 pose proof (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C0 f (pi A B)
 (ready M.old_scope) (ready M.old_normal) (original_model _ _ mo) (original_model _ _ mh)
 (normal_model _ _ mo) (normal_model _ _ mh) head) as np.
 pose proof (and_right _ _ _ (ArithmeticFusedZeroHead.children G H ArithmeticBinaryConstructors.PiNode k A B mh np)) as nb.
 pose proof (and_right _ _ _ (ArithmeticFusedZeroHead.children G H ArithmeticBinaryConstructors.AppNode k f u mh normal)) as nu.
 pose proof (ArithmeticJointApplicationAssembly.normal_fact _ O H ArithmeticNormalizedProgram.ReadN _ mo mh sx nx ru) as rh.
 pose proof (ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ k u du un (normal_model _ _ mh) nu rh) as eu.
 assert (ss:derives G (fact (syntax_table H) (Succ (syntax_bound H)) Substitute [Zero;u;B;s])).
 { eapply ArithmeticFactTransport.transport;[|exact (ArithmeticJointStructuralCases.original_fact G O H Substitute _ mo mh sx sub)].
 split;[apply eq_reflexivity|split;[apply ArithmeticEquality.symmetry;exact eu|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticFusedZeroFrameBounds.terminal_environment _ _ _ _ _ state mh (M.terminal_cover _ _ _ _ _ ready state)) as old.
 pose proof (and_left _ _ _ child) as ch.
 pose proof (ArithmeticFusedZeroFrameBounds.terminal_environment _ _ _ _ _ ch mh (M.terminal_cover _ _ _ _ _ ready ch)) as lifted.
 eapply (N.construct G H (args size syntax aux n k E (z 12) B u s T Z U V c)).
 change (derives G (ArithmeticElementaryNormalTypeNaturality.inputs H (args size syntax aux n k E (z 12) B u s T Z U V c))).
 apply and_intro;[exact mh|apply and_intro;[exact nb|apply and_intro;[exact nu|]]].
 apply and_intro;[exact (and_right _ _ _ old)|apply and_intro;[exact (and_left _ _ _ old)|]].
 apply and_intro;[exact (and_left _ _ _ lifted)|apply and_intro;[exact (and_right _ _ _ child)|]].
 apply and_intro;[exact (ArithmeticFusedZeroTypedApplication.source_scope _ _ _ _ mh nu (scope_head G O H _ _ _ _ arg (ready M.old_scope)))|].
 apply and_intro;[exact (ArithmeticFusedZeroTypedApplication.source_scope _ _ _ _ mh nb (scope_head G O H _ _ _ _ cod (ready M.old_scope)))|].
 apply and_intro;[exact ss|apply and_intro;[exact (ArithmeticJointApplicationAssembly.normal_fact _ O H ArithmeticNormalizedProgram.ReadN _ mo mh sx nx rs)|]].
 apply and_intro;[exact rb|apply and_intro;[exact ra|apply and_intro;[exact rt|]]].
 apply and_intro;[exact sm|apply and_intro;[exact nm|apply and_intro;exact budget]].
Defined.
Definition at_frame G F0 q (v z:nat->term) k C0 f u A B b X s c du un T Z U V
 (O:=F.origin F0) (H:=F.terminal F0) (n:=v 12) (D:=v 13) (E:=v 14)
 (ready:M.ready G F0) (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (budget:derives G (Le (cap H) (Q.src_bound q))) (state:derives G (F.state F0 v k C0))
 (child:derives G (L.at_child F0 z k C0 A n D E X))
 (head:derives G (typing O k C0 f (pi A B)))
 (arg:derives G (typing O k C0 u A)) (cod:derives G (typing O (Succ k) (ext C0 A) B (unary TSort b)))
 (normal:derives G (nf H k (app f u))) (ru:derives G (read O k u du un))
 (sub:derives G (fact (syntax_table O) (Succ (syntax_bound O)) Substitute [Zero;un;B;s]))
 (rs:derives G (read O k s c T)) (rb:derives G (replaced H Zero (Succ n) (lift (z 12)) B Z))
 (ra:derives G (replaced H Zero n E u U)) (rt:derives G (replaced H Zero n E T V)):
 derives G (computed q n U Z V).
Proof. exact (at_models G F0 (Q.src_bound q) (Q.src_original q) (Q.src_aux q) v z k C0 f u A B b X s c du un T Z U V ready
 (ArithmeticTypingOffsetSetup.source_original _ _ mq) (ArithmeticTypingOffsetSetup.source_auxiliary _ _ mq)
 budget state child head arg cod normal ru sub rs rb ra rt). Defined.
End ArithmeticFusedIndexedApplicationRead.
Print Assumptions ArithmeticFusedIndexedApplicationRead.funding.
Print Assumptions ArithmeticFusedIndexedApplicationRead.at_frame.
