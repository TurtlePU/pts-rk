(** In both application source clauses, sorts and every de Bruijn variable
    satisfy the endpoint obligation. Three binary syntax shapes remain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourcePremiseInduction ArithmeticSourceApplicationSelection ArithmeticSourceApplicationObservations
 ArithmeticSourceApplicationLeafCases ArithmeticSourceApplicationDeclarationOrigin ArithmeticOuterCodomainVariable ArithmeticOuterVariableEndpoint ArithmeticSelectedVariableClassifier
 ArithmeticTypedHeadCases ArithmeticVariableIndexObservation ArithmeticVariableEndpointTyping ArithmeticFundedDeclarationLookup ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceImages ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceVariableRank.
Module ArithmeticSourceApplicationHeadCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation var:=(unary TVar).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSourceApplicationObservations.observations.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target.
Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation tested:=ArithmeticSourceApplicationObservations.tested.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation lift_obs:=ArithmeticSourceApplicationObservations.lift.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Ltac ren_target:=rewrite ArithmeticSourceApplicationObservations.target_ren,at_model_rename.
Local Ltac ren_tag m H:=let z:=fresh in pose proof (m _ H) as z;cbn [rename_formula] in z;rewrite ArithmeticArgumentPruning.unary_rename in z;try rewrite ArithmeticSourceApplicationSelection.sub_ren in z;exact z.
Local Ltac ren_obs G m O:=let z:=fresh in pose proof (lift_obs G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as z;exact z.
Definition with_declaration G b e mid stop r d h C p w s v q L K u z a i U g j (O:obs G b e mid stop r d h C p w s None v q L K u z)
 (E:derives G (Eq (w 1)(var a))) (NV:derives G (raw (at_model mid) Natural [a;Succ i]))
 (LU:derives G (lookup (at_model mid)(p 1) i U)) (NU:derives G (normal (at_model mid)(p 0) U)) (SU:derives G (sorted (at_model mid)(p 0)(p 1) U g j)):
 derives G (target None (at_model stop) p w u z).
Proof.
 pose proof (ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as paid.
 destruct O as [B D V F H Z];pose proof (ArithmeticSourceApplicationObservations.source_type _ _ p w None (and_left _ _ _ paid) D) as t.
 pose proof (and_left _ _ _ D) as child;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as product.
 eapply (ArithmeticOuterVariableEndpoint.at_declaration G (at_model mid)(at_model stop)(share v q) v (p 0)(p 1)(w 10) U (w 11)(w 2)(w 1)(w 14)(w 15) g j (w 16) a i L K (w 15) u z).
 all:first [exact LU|exact NU|exact SU|exact t|exact E|exact NV|get paid|get product|exact (ArithmeticTypedSourceParallelContractum.shared_model G v q F)|eapply and_right;first [exact H|exact Z]].
Defined.
Definition successor G b e mid stop r d h C p w s mode v q L K u z a i (O:obs G b e mid stop r d h C p w s mode v q L K u z)
 (E:derives G (Eq (sub mode w)(var a))) (NV:derives G (raw (at_model mid) Natural [a;Succ i])):derives G (target mode (at_model stop) p w u z).
Proof.
 pose proof O as initial;pose proof (ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as paid.
 destruct O as [B D V F H Z];pose proof (and_left _ _ _ paid) as mp.
 pose proof (ArithmeticSourceApplicationObservations.source_type G _ p w mode mp D) as t.
 destruct mode as [k|].
 - pose proof (and_left _ _ _ D) as child;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as arg.
   eapply (ArithmeticOuterCodomainVariable.reenter G (at_model mid)(at_model stop)(share v q) v (p 0)(p 1)(w 10)(w 11)(w 2)(w 16) a i K (w 15) z).
   all:first [exact t|exact E|exact NV|get paid|exact (ArithmeticTypedSourceParallelContractum.shared_model G v q F)|eapply ArithmeticTypedSourceImages.typed;exact arg|eapply and_right;exact Z].
 - assert (vt:derives G (typing (at_model mid)(Succ(p 0))(ext (p 1)(w 10))(var a)(w 11))) by (eapply ArithmeticFactTransport.transport;[|exact t];fields).
   pose proof (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ mp NV vt) as lo.
   destruct B as [ce seg fund last rest code0 raw0 gd orig].
   pose proof (ArithmeticSourceApplicationDeclarationOrigin.select G e mid (p 0) C (p 1) i ce orig (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ lo))) as chosen.
   eapply ArithmeticFundedDeclarationLookup.observe;[exact chosen|];intros J f U g j m lk nf st;ren_target.
   eapply (with_declaration J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f a)(rn f i) U g j);[ren_obs G m initial|ren_tag m E| |exact lk|exact nf|exact st].
   pose proof (m _ NV) as nv;rewrite fact_rename in nv;exact nv.
Defined.
Definition by_index G b e mid stop r d h C p w s mode v q L K u z a i (O:obs G b e mid stop r d h C p w s mode v q L K u z)
 (E:derives G (Eq (sub mode w)(var a))) (N:derives G (raw (at_model mid) Natural [a;i])):derives G (target mode (at_model stop) p w u z).
Proof.
 eapply ArithmeticVariableIndexObservation.split;[exact N| |].
 - intros J f m nv;ren_target;pose proof (lift_obs G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as ob;destruct ob as [B D V F H Z].
   eapply (ArithmeticSourceApplicationLeafCases.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f a) true B D V);[apply and_intro;[ren_tag m E|exact nv]|exact F|exact H|exact Z].
 - intros J f k m nv;ren_target;eapply (successor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f a) k);[ren_obs G m O|ren_tag m E|exact nv].
Defined.
Definition variable G b e mid stop r d h C p w s mode v q L K u z a (O:obs G b e mid stop r d h C p w s mode v q L K u z)
 (E:derives G (Eq (sub mode w)(var a))):derives G (target mode (at_model stop) p w u z).
Proof.
 pose proof O as initial;destruct O as [B D V F H Z];destruct B as [ce seg fund last rest code0 raw0 gd orig].
 pose proof (ArithmeticSourceApplicationSelection.input _ _ _ fund) as mp;pose proof (ArithmeticSourceApplicationObservations.source_type G _ p w mode mp D) as ty.
 assert (t:derives G (typing (at_model mid)(Succ(p 0))(ext (p 1)(w 10))(var a)(tested mode w))) by (eapply ArithmeticFactTransport.transport;[|exact ty];fields).
 eapply ArithmeticVariableIndexObservation.observe;[exact mp|exact t|];intros J f i m nv;ren_target.
 eapply (by_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f a) i);[ren_obs G m initial|ren_tag m E|exact nv].
Defined.
Definition nodes:=forall G b e mid stop r d h C p w s mode v q L K u z shape left right,
 obs G b e mid stop r d h C p w s mode v q L K u z->derives G (Eq (sub mode w)(binary (ArithmeticBinaryConstructors.tag shape) left right))->derives G (target mode (at_model stop) p w u z).
Theorem endpoints (close:nodes):ArithmeticSourceApplicationSelection.endpoints.
Proof.
 intros G b e mid stop r d h C p w s mode v q L K u z B D V F H Z.
 pose (O:=ArithmeticSourceApplicationObservations.Obs G b e mid stop r d h C p w s mode v q L K u z B D V F H Z).
 destruct B as [ce seg fund last rest code0 raw0 gd orig];pose proof (ArithmeticSourceApplicationSelection.input _ _ _ fund) as mp.
 eapply ArithmeticTypedHeadCases.cases;[exact mp|exact (ArithmeticSourceApplicationObservations.source_type G _ p w mode mp D)| |].
 - intros J f var0 a m eq;ren_target;rewrite ArithmeticSourceApplicationSelection.sub_ren in eq.
   pose proof (lift_obs G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as ob.
   destruct var0;[eapply variable;[exact ob|exact eq]|destruct ob as [base dd vv fr hu hz]].
   eapply (ArithmeticSourceApplicationLeafCases.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a false base dd vv);[exact eq|exact fr|exact hu|exact hz].
 - intros J f shape left right m eq;ren_target;rewrite ArithmeticSourceApplicationSelection.sub_ren in eq.
   eapply close;[ren_obs G m O|exact eq].
Qed.
End ArithmeticSourceApplicationHeadCases.
Print Assumptions ArithmeticSourceApplicationHeadCases.endpoints.
