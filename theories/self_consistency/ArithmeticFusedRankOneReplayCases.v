(** Source-syntax branches of the rank-one downward replay. A local binder
    retains the true lifted environment. An application fires the actual
    replayed head after sizing both computed siblings. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticPairDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations ArithmeticHereditaryNormal
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticPairEnvelope ArithmeticEnvironmentLiftBudget
 ArithmeticFusedZeroBinderBudget ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedRankOneApplyReplay ArithmeticFusedRankOneResetReplay ArithmeticFusedRankOneReplaySyntax
 ArithmeticJointApplicationBounds ArithmeticScopeViews ArithmeticScopePolynomialRecovery ArithmeticNaturalHeadRecovery ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedLiftResult.
Module ArithmeticFusedRankOneReplayCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Definition aligned G S m t d n k E v x y z u (H:derives G (source S m t d n k E v))
 (ET:derives G (Eq x t)) (EN:derives G (Eq y n)) (EE:derives G (Eq z E)) (EV:derives G (Eq u v)):
 derives G (source S m x d y k z u).
Proof.
 assert (P:derives G (ArithmeticFusedZeroBinderBudget.profile m d n k E)) by (get H).
 apply and_intro;[eapply left_equality;[apply symmetry,addition_left;exact ET|get H]|apply and_intro].
 - apply and_intro;[eapply left_equality;[apply symmetry;exact EN|get P]|apply and_intro;[get P|]].
   eapply left_equality;[apply symmetry,addition_left;exact EE|get P].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)))];
 split;[apply symmetry;exact EN|split;[apply eq_reflexivity|split;[apply symmetry;exact EE|exact tt]]]|].
   assert (NE:derives G (ArithmeticHereditaryNormalSyntax.environment S n E)) by (get H).
   assert (SC:derives G (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;t])) by (get H).
   assert (RV:derives G (replaced S (Succ Zero) n E t v)) by (get H).
   apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact NE];split;[apply symmetry;exact EN|split;[apply symmetry;exact EE|exact tt]]|].
   apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact SC];split;[apply eq_reflexivity|split;[apply symmetry;exact ET|exact tt]]|].
   eapply ArithmeticFactTransport.transport;[|exact RV];split;[apply eq_reflexivity|];repeat (split;[apply symmetry;assumption|]);exact tt.
Defined.
Definition same G S m t d n k E v a x (H:derives G (source S m t d n k E v)) (C:derives G (Le (Succ a) t))
 (SC:derives G (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;a]))
 (R:derives G (replaced S (Succ Zero) n E a x)):derives G (source S m a d n k E x).
Proof. apply and_intro;[eapply move;[get H|exact C]|apply and_intro;[get H|apply and_intro;[get H|apply and_intro;[get H|apply and_intro;assumption]]]]. Defined.
Definition sort G S N m T d n k E a (M:derives G (models S N m T)) (H:derives G (source S m (unary TSort a) d n k E (unary TSort a)))
 (ST:derives G (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [n;unary TSort a])):
 derives G (replaced N (Succ Zero) n E (unary TSort a) (unary TSort a)).
Proof.
 pose proof (and_left _ _ _ M) as P. assert (MN:derives G (conditions N)) by (get P). assert (MS:derives G (conditions S)) by (get P).
 assert (CS:derives G (Le (cost m) (syntax_bound N))) by (get P). pose proof (fields _ _ _ _ _ _ _ _ _ H) as D.
 eapply ArithmeticHereditaryConstructors.replace_sort;[exact (worker_model _ _ MN)| |exact (head _ _ _ _ _ _ _ _ _ _ _ M H)].
 eapply (ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (visible m));[exact (original_model _ _ MS)|exact (original_model _ _ MN)|pay CS|exact ST|get D|get D].
Defined.
Definition variable G S N m T d n k E a i u (M:derives G (models S N m T)) (H:derives G (source S m (unary TVar a) d n k E u))
 (GT:derives G (ArithmeticFusedRankOneEnvironmentReplay.getf S E i u))
 (NG:derives G (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Natural [a;i])):
 derives G (replaced N (Succ Zero) n E (unary TVar a) u).
Proof.
 pose proof (and_left _ _ _ M) as P. assert (MN:derives G (conditions N)) by (get P). assert (MS:derives G (conditions S)) by (get P).
 assert (CS:derives G (Le (cost m) (syntax_bound N))) by (get P). pose proof (fields _ _ _ _ _ _ _ _ _ H) as D.
 eapply (ArithmeticHereditaryConstructors.replace_variable _ _ _ _ _ _ _ _ a i u);[exact (worker_model _ _ MN)| | |exact (head _ _ _ _ _ _ _ _ _ _ _ M H)].
 - eapply (ArithmeticFusedRankOneEnvironmentReplay.lookup _ S N (visible m) T n k E i u);[exact (environment _ _ _ _ _ M)|
 apply and_intro;[get H|apply and_intro;[get D|apply and_intro;get D]]|eapply ArithmeticScopeViews.variable_bound;[exact (original_model _ _ MS)|get H|exact NG]|exact GT].
 - eapply (ArithmeticNaturalHeadRecovery.bounded _ _ _ _ _ a i (visible m));[exact (original_model _ _ MS)|exact (original_model _ _ MN)|pay CS|exact NG|].
   eapply transitive with (t:=unary TVar a);[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|get D].
Defined.
Definition tag (lam:bool):=if lam then TLam else TPi.
Definition binder G lam S N m T d n k E a b x y F (M:derives G (models S N m T))
 (H:derives G (source S m (binary (tag lam) a b) d n k E (binary (tag lam) x y)))
 (LA:derives G (row S N m a)) (LB:derives G (row S N m b))
 (RA:derives G (replaced S (Succ Zero) n E a x)) (SH:derives G (ArithmeticSupportedLiftResult.shifted S E F))
 (RB:derives G (replaced S (Succ Zero) (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted F) b y)):
 derives G (replaced N (Succ Zero) n E (binary (tag lam) a b) (binary (tag lam) x y)).
Proof.
 pose proof (and_left _ _ _ M) as P. assert (MN:derives G (conditions N)) by (get P). assert (MS:derives G (conditions S)) by (get P).
 pose proof (fields _ _ _ _ _ _ _ _ _ H) as D.
 assert (ST:derives G (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;binary (tag lam) a b])) by (get H).
 assert (CC:derives G (And (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;a])
 (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [Succ k;b]))) by (destruct lam;
 first [exact (ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ (original_model _ _ MS) ST)|
 exact (ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ (original_model _ _ MS) ST)]).
 pose proof (ArithmeticFusedRankOneEnvironmentReplay.lift _ S N (visible m) T n k E F (environment _ _ _ _ _ M)
 ltac:(apply and_intro;[get H|apply and_intro;[get D|apply and_intro;get D]]) SH) as LF.
 pose proof (ArithmeticTypedDestinationCarriers.worker G N S EnvScope [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted F] MN MS ltac:(get P) ltac:(get P) (and_right _ _ _ LF)) as ES.
 pose proof (ArithmeticFusedZeroBinderBudget.next G S m d n k E F MS SH ltac:(get H)) as RK.
 pose proof (ArithmeticHereditaryNormalOperations.lifted_normal G S n E F MS
 (ArithmeticJointApplicationBounds.worker_field _ S Replace [Succ Zero;n;E;a;x] 1 RA)
 (ArithmeticJointApplicationBounds.worker_field _ S Replace [Succ Zero;Succ n;ArithmeticLiftedEnvironmentSyntax.lifted F;b;y] 2 RB) ltac:(get H) SH) as NF.
 pose proof (use_row _ _ _ _ _ _ _ _ _ _ LA (same _ _ _ _ _ _ _ _ _ _ _ H (ArithmeticBinaryConstructors.first_bound _ _ _ _) (and_left _ _ _ CC) RA)) as XA.
 assert (B:derives G (source S m b (Succ d) (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted F) y)).
 { apply and_intro;[eapply enter;[get H|apply ArithmeticBinaryConstructors.second_bound]|apply and_intro;[exact RK|apply and_intro;[exact ES|apply and_intro;[exact NF|apply and_intro;[eapply and_right;exact CC|exact RB]]]]]. }
 pose proof (use_row _ _ _ _ _ _ _ _ _ _ LB B) as YB.
 pose proof (head _ _ _ _ _ _ _ _ _ _ _ M H) as HH.
 destruct lam;[eapply ArithmeticHereditaryConstructors.replace_lambda|eapply ArithmeticHereditaryConstructors.replace_product];
 first [exact (worker_model _ _ MN)|exact XA|exact (and_left _ _ _ LF)|exact YB|exact HH].
Defined.
Definition application G S N m T d n k E a b x y v (M:derives G (models S N m T))
 (H:derives G (source S m (binary TApp a b) d n k E v)) (LA:derives G (row S N m a)) (LB:derives G (row S N m b))
 (RA:derives G (replaced S (Succ Zero) n E a x)) (RB:derives G (replaced S (Succ Zero) n E b y))
 (AP:derives G (ArithmeticFusedRankOneApplyReplay.app S n x y v)):
 derives G (replaced N (Succ Zero) n E (binary TApp a b) v).
Proof.
 pose proof (and_left _ _ _ M) as P. assert (MN:derives G (conditions N)) by (get P). assert (MS:derives G (conditions S)) by (get P).
 pose proof (fields _ _ _ _ _ _ _ _ _ H) as D.
 pose proof (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ k a b (original_model _ _ MS) ltac:(get H)) as CC.
 pose proof (same _ _ _ _ _ _ _ _ _ _ _ H (ArithmeticBinaryConstructors.first_bound _ _ _ _) (and_left _ _ _ CC) RA) as A0.
 pose proof (same _ _ _ _ _ _ _ _ _ _ _ H (ArithmeticBinaryConstructors.second_bound _ _ _ _) (and_right _ _ _ CC) RB) as B0.
 pose proof (bound _ _ _ _ _ _ _ _ _ MS A0) as VX. pose proof (bound _ _ _ _ _ _ _ _ _ MS B0) as VY.
 assert (CS:derives G (Le (cost m) (syntax_bound N))) by (get P). assert (CW:derives G (Le (cost m) (worker_bound N))) by (get P). assert (CN:derives G (Le (cost m) (normal_bound N))) by (get P).
 assert (AD:derives G (ArithmeticFusedRankOneApplyReplay.data S N (sibling m) n x y v)).
 { apply and_intro;[exact MS|apply and_intro;[exact MN|apply and_intro;[get P|apply and_intro;[get P|apply and_intro]]]].
   - apply and_intro;[pay CS|apply and_intro;[pay CW|pay CN]].
   - apply and_intro;[pay CW|apply and_intro;[eapply transitive;[get D|apply ArithmeticAdditionCancellation.extend_right]|]].
     apply and_intro;[eapply transitive;[exact VX|apply ArithmeticDigitBounds.extend_left]|apply and_intro;[eapply transitive;[exact VY|apply ArithmeticDigitBounds.extend_left]|]].
     apply and_intro;[eapply ArithmeticHereditaryNormal.replace_normal;[exact MS|exact RA|get H]|apply and_intro;[eapply ArithmeticHereditaryNormal.replace_normal;[exact MS|exact RB|get H]|exact AP]]. }
 pose proof (ArithmeticFusedRankOneApplyReplay.recover _ _ _ _ _ _ _ _ AD) as RV.
 eapply ArithmeticHereditaryConstructors.replace_application;[exact (worker_model _ _ MN)|exact (use_row _ _ _ _ _ _ _ _ _ _ LA A0)|
 exact (use_row _ _ _ _ _ _ _ _ _ _ LB B0)|eapply and_right;exact RV|exact (head _ _ _ _ _ _ _ _ _ _ _ M H)].
Defined.
End ArithmeticFusedRankOneReplayCases.
Print Assumptions ArithmeticFusedRankOneReplayCases.binder.
Print Assumptions ArithmeticFusedRankOneReplayCases.application.
