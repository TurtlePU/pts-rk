(** Scope determines which of the four non-lambda head clauses applies.
    The caller may present the developed function as an arbitrary raw term. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticParallelPassShapes ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticLiftedPassRigid.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation tm:=(binary TApp).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition traced G p n t l x a u (H:derives G (Eq x u)) (E:derives G (edge p n t l x a)):derives G (edge p n t l u a).
Proof. eapply ArithmeticFactTransport.transport;[|exact E];repeat first [split|apply eq_reflexivity|exact H|exact tt]. Defined.
Definition choosing G p q shape d n t u l r g h e x y a b j z w (M:derives G (ready p q)) (E:derives G (Eq x (rigid shape z w)))
 (L:derives G (edge p n t l x a)) (R:derives G (edge p n u r y b)) (P:derives G (row p d n (tm t u) (app g l r) g h))
 (N:derives G (row p e n (tm x y) (app g a b) g j)):derives G (edge p n (tm t u) (app g l r) (tm x y) (app g a b)).
Proof.
 pose proof (binary_equal G TApp x y (rigid shape z w) y E (eq_reflexivity _ y)) as e0.
 eapply traced;[apply symmetry;exact e0|];eapply (ArithmeticLiftedPassRows.keep G p shape d n t u l r g h e z w y a b j);[do 3 eapply and_right;exact M|exact (traced _ _ _ _ _ _ _ _ E L)|exact R|exact P|eapply ArithmeticUniformLambdaView.move;[apply eq_reflexivity|apply eq_reflexivity|exact e0|exact N]].
Qed.
Theorem advance G p q d n t u l r g h e x y a b j (M:derives G (ready p q)) (raw:derives G (ArithmeticCheckerFacts.model (p 1) (p 3) (Succ(p 1)))) (sc:derives G (ArithmeticCheckerFacts.fact (p 3) (Succ(p 1)) Scope [n;x])) (H:derives G (Not (lambda x)))
 (L:derives G (edge p n t l x a)) (R:derives G (edge p n u r y b)) (P:derives G (row p d n (tm t u) (app g l r) g h))
 (N:derives G (row p e n (tm x y) (app g a b) g j)):derives G (edge p n (tm t u) (app g l r) (tm x y) (app g a b)).
Proof.
 eapply (ArithmeticParallelPassShapes.inspect G (p 1) (p 3) n x _ raw sc);intros K f shape z w m E.
 rewrite ArithmeticLiftedPassInvariant.graph_ren,!binary_rename;unfold app;rewrite !ArithmeticCallSyntax.pair_rename.
 pose proof (m _ M) as mm;rewrite ArithmeticLiftedPassStorage.ready_ren in mm.
 pose proof (m _ L) as ll;rewrite ArithmeticLiftedPassInvariant.graph_ren in ll;pose proof (m _ R) as rr;rewrite ArithmeticLiftedPassInvariant.graph_ren in rr;pose proof (m _ P) as pp;rewrite ArithmeticUniformStampObservers.row_ren,binary_rename in pp;unfold app in pp;rewrite !ArithmeticCallSyntax.pair_rename in pp.
 pose proof (m _ N) as nn;rewrite ArithmeticUniformStampObservers.row_ren,binary_rename in nn;unfold app in nn;rewrite !ArithmeticCallSyntax.pair_rename in nn.
 destruct shape as [[]|[]];first [eapply (choosing _ _ _ ArithmeticWorkerBodyParallelProgram.SortHead _ _ _ _ _ _ _ _ _ _ _ _ _ _ z w mm E ll rr pp nn)|eapply (choosing _ _ _ ArithmeticWorkerBodyParallelProgram.VariableHead _ _ _ _ _ _ _ _ _ _ _ _ _ _ z w mm E ll rr pp nn)|eapply (choosing _ _ _ ArithmeticWorkerBodyParallelProgram.ProductHead _ _ _ _ _ _ _ _ _ _ _ _ _ _ z w mm E ll rr pp nn)|eapply (choosing _ _ _ ArithmeticWorkerBodyParallelProgram.ApplicationHead _ _ _ _ _ _ _ _ _ _ _ _ _ _ z w mm E ll rr pp nn)|idtac].
 apply false_elim;eapply imp_elim;[pose proof (m _ H) as hh;unfold Not in hh;cbn [rename_formula] in hh;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in hh;exact hh|eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact E|apply ArithmeticTypedEnvironment.lambda_intro]].
Qed.
End ArithmeticLiftedPassRigid.
Print Assumptions ArithmeticLiftedPassRigid.advance.
