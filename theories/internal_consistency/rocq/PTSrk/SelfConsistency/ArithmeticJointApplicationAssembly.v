(** Construct application workers in the EXACT recursive worker table, while
    exporting typing and normality to separate larger models. The explicit field
    envelope controls heads and outputs; no worker-model enlargement occurs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedReplacementSyntax ArithmeticFactTransport
 ArithmeticWorkerTransportNeutral ArithmeticElementaryNormalTypeNaturality ArithmeticElementaryTypingApplication
 ArithmeticElementaryTypeAlignment ArithmeticTypedApplication ArithmeticHereditaryConstructors ArithmeticJointApplicationBounds.
Module ArithmeticJointApplicationAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition fields Q (f:nat->term) F : nat->term:=fun i=>match i with
 |15=>syntax_bound Q |16=>syntax_table Q |17=>normal_bound Q |18=>normal_table Q
 |20=>F |_=>f i end.
Definition compare_fields Q (f:nat->term) s c V : nat->term:=fun i=>match i with
 |15=>syntax_bound Q |16=>syntax_table Q |17=>normal_bound Q |18=>normal_table Q
 |19=>s |20=>c |21=>V |_=>f i end.

Definition normal_fact G N Q op xs (MN:derives G (conditions N)) (MQ:derives G (conditions Q))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q))) (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table N) (Succ (normal_bound N)) op xs)) :
 derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) op xs).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs CN CB
 (original_model G N MN) (original_model G Q MQ) (normal_model G N MN) (normal_model G Q MQ) HF). Defined.
Definition result_of_point G P Q B W T r k C n D E t A u V
 (BU:derives G (Le u B)) (BV:derives G (Le V B))
 (HP:derives G (ArithmeticTypedReplacementSyntax.point P Q W T r k C n D E t A u V)) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q B W T r k C n D E t A).
Proof. eapply ArithmeticTypedReplacementSyntax.introduce;[exact BU|exact BV| | | | |].
 - eapply and_left;exact HP.
 - eapply and_left;eapply and_right;exact HP.
 - eapply and_left;do 2 eapply and_right;exact HP.
 - eapply and_left;do 3 eapply and_right;exact HP.
 - do 4 eapply and_right;exact HP.
Defined.

Definition neutral G P N Q q r k C t (f:nat->term) x y B
 (MQ:derives G (conditions Q))
 (HI:derives G (ArithmeticElementaryNormalTypeNaturality.inputs N
  (fields Q f (ArithmeticWorkerTransportNeutral.head_term q x y))))
 (HD:derives G (ArithmeticElementaryTypingApplication.data
  (fields Q f (ArithmeticWorkerTransportNeutral.head_term q x y))))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (CAP:derives G (Le (ArithmeticJointApplicationBounds.limit B) (worker_bound N)))
 (BF:forall i,i<8->derives G (Le (nth i [r;f 0;f 2;t;f 5;
   ArithmeticWorkerTransportNeutral.head_term q x y;f 9;f 10] Zero) B))
 (RF:derives G (replaced N r (f 0) (f 2) t (ArithmeticWorkerTransportNeutral.head_term q x y)))
 (RU:derives G (replaced N r (f 0) (f 2) (f 5) (f 9)))
 (RC:derives G (replaced N r (f 0) (f 2) (f 7) (f 10))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q (ArithmeticJointApplicationBounds.node B)
 (worker_bound N) (worker_table N) r k C (f 0) (f 19) (f 2) (binary TApp t (f 5)) (f 7)).
Proof.
 pose proof (ArithmeticElementaryNormalTypeNaturality.ready G N _ HI) as MN.
 pose proof (ArithmeticElementaryNormalTypeNaturality.environment_normal G N _ HI) as NE.
 assert (VO:derives G (Le (binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) (f 9)) (ArithmeticJointApplicationBounds.node B))).
 { apply ArithmeticJointApplicationBounds.node_bound;[exact (BF 5 ltac:(lia))|exact (BF 6 ltac:(lia))]. }
 assert (AH:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply
   [r;f 0;ArithmeticWorkerTransportNeutral.head_term q x y;f 9;binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) (f 9)]) (ArithmeticJointApplicationBounds.limit B))).
 { apply ArithmeticJointApplicationBounds.apply_bound;
   [exact (BF 0 ltac:(lia))|exact (BF 1 ltac:(lia))|exact (BF 5 ltac:(lia))|exact (BF 6 ltac:(lia))|exact VO]. }
 assert (RH:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
   [r;f 0;f 2;binary TApp t (f 5);binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) (f 9)]) (ArithmeticJointApplicationBounds.limit B))).
 { apply ArithmeticJointApplicationBounds.replace_bound;
   [exact (BF 0 ltac:(lia))|exact (BF 1 ltac:(lia))|exact (BF 2 ltac:(lia))|exact (BF 3 ltac:(lia))|exact (BF 4 ltac:(lia))|exact VO]. }
 assert (RFnew:derives G (replaced N r (f 0) (f 2) (binary TApp t (f 5))
   (binary TApp (ArithmeticWorkerTransportNeutral.head_term q x y) (f 9)))).
 { eapply ArithmeticHereditaryConstructors.replace_application;
   [exact (worker_model G N MN)|exact RF|exact RU| |eapply transitive;[exact RH|exact CAP]].
   eapply ArithmeticTypedApplication.neutral_worker;[exact MN|eapply transitive;[exact AH|exact CAP]]. }
 pose proof (normal_fact G N Q ArithmeticNormalizedProgram.Normal _ MN MQ CB CN
   (ArithmeticHereditaryNormal.replace_normal G N r (f 0) (f 2) (binary TApp t (f 5)) _ MN RFnew NE)) as NO.
 eapply result_of_point;[exact VO| |].
 - eapply transitive;[exact (BF 7 ltac:(lia))|apply ArithmeticJointApplicationBounds.node_cover].
 - unfold ArithmeticTypedReplacementSyntax.point.
   apply and_intro;[exact RFnew|apply and_intro;[exact RC|apply and_intro;[|apply and_intro;[exact NO|]]]].
   + exact (ArithmeticElementaryTypingApplication.construct G N
      (fields Q f (ArithmeticWorkerTransportNeutral.head_term q x y)) HI HD).
   + apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply ArithmeticTypedApplication.not_lambda|apply here].
Defined.

Definition beta G P N Q q k C t A body v V s c b bv (f:nat->term) B
 (MQ:derives G (conditions Q))
 (HI:derives G (ArithmeticElementaryNormalTypeNaturality.inputs N (compare_fields Q f s c V)))
 (HC:derives G (ArithmeticElementaryTypeAlignment.comparison (compare_fields Q f s c V)))
 (CB:derives G (Le (syntax_bound N) (syntax_bound Q)))
 (CN:derives G (Le (normal_bound N) (normal_bound Q)))
 (CAP:derives G (Le (ArithmeticJointApplicationBounds.limit B) (worker_bound N)))
 (BF:forall i,i<9->derives G (Le (nth i [Succ q;f 0;f 2;t;f 5;binary TLam A body;f 9;v;f 10] Zero) B))
 (RF:derives G (replaced N (Succ q) (f 0) (f 2) t (binary TLam A body)))
 (RU:derives G (replaced N (Succ q) (f 0) (f 2) (f 5) (f 9)))
 (RC:derives G (replaced N (Succ q) (f 0) (f 2) (f 7) (f 10)))
 (RS:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
  ArithmeticHereditaryProgram.SubstituteForm [q;Zero;f 0;body;f 9;v]))
 (TV:derives G (typing N (f 0) (f 19) v V))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (RB:derives G (Le bv (Succ q)))
 (TC:derives G (typing P k C (f 7) (unary TSort b))) :
 derives G (ArithmeticTypedReplacementSyntax.result P Q (ArithmeticJointApplicationBounds.node B)
 (worker_bound N) (worker_table N) (Succ q) k C (f 0) (f 19) (f 2) (binary TApp t (f 5)) (f 7)).
Proof.
 pose proof (ArithmeticElementaryNormalTypeNaturality.ready G N _ HI) as MN.
 pose proof (ArithmeticElementaryNormalTypeNaturality.environment_normal G N _ HI) as NE.
 pose proof (normal_fact G N Q ArithmeticNormalizedProgram.Typing _ MN MQ CB CN TV) as TVQ.
 pose proof (ArithmeticElementaryTypeAlignment.construct G N (compare_fields Q f s c V) HI HC) as EV.
 pose proof (ArithmeticTypedEnvironment.class_intro G P (Succ q) k C (f 7) b bv NB RB TC) as CL.
 assert (VO:derives G (Le v (ArithmeticJointApplicationBounds.node B))) by
  (eapply transitive;[exact (BF 7 ltac:(lia))|apply ArithmeticJointApplicationBounds.node_cover]).
 assert (AH:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Apply
   [Succ q;f 0;binary TLam A body;f 9;v]) (ArithmeticJointApplicationBounds.limit B))).
 { apply ArithmeticJointApplicationBounds.apply_bound;
   [exact (BF 0 ltac:(lia))|exact (BF 1 ltac:(lia))|exact (BF 5 ltac:(lia))|exact (BF 6 ltac:(lia))|exact VO]. }
 assert (RH:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
   [Succ q;f 0;f 2;binary TApp t (f 5);v]) (ArithmeticJointApplicationBounds.limit B))).
 { apply ArithmeticJointApplicationBounds.replace_bound;
   [exact (BF 0 ltac:(lia))|exact (BF 1 ltac:(lia))|exact (BF 2 ltac:(lia))|exact (BF 3 ltac:(lia))|exact (BF 4 ltac:(lia))|exact VO]. }
 assert (RFnew:derives G (replaced N (Succ q) (f 0) (f 2) (binary TApp t (f 5)) v)).
 { eapply ArithmeticHereditaryConstructors.replace_application;
   [exact (worker_model G N MN)|exact RF|exact RU| |eapply transitive;[exact RH|exact CAP]].
   eapply ArithmeticHereditaryConstructors.apply_beta;
   [exact (worker_model G N MN)|exact RS|eapply transitive;[exact AH|exact CAP]]. }
 pose proof (normal_fact G N Q ArithmeticNormalizedProgram.Normal _ MN MQ CB CN
   (ArithmeticHereditaryNormal.replace_normal G N (Succ q) (f 0) (f 2) (binary TApp t (f 5)) v MN RFnew NE)) as NO.
 eapply result_of_point;[exact VO| |].
 - eapply transitive;[exact (BF 8 ltac:(lia))|apply ArithmeticJointApplicationBounds.node_cover].
 - unfold ArithmeticTypedReplacementSyntax.point.
   apply and_intro;[exact RFnew|apply and_intro;[exact RC|apply and_intro;[|apply and_intro;[exact NO|]]]].
   + eapply ArithmeticFactTransport.transport;[|exact TVQ].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EV|exact tt]]]].
   + apply imp_intro,imp_intro;apply under,under;exact CL.
Defined.
End ArithmeticJointApplicationAssembly.
Print Assumptions ArithmeticJointApplicationAssembly.neutral.
Print Assumptions ArithmeticJointApplicationAssembly.beta.
