(** In EA, a hereditary observation on an application-free source uses only rank-preserving constructor rules. The same output is computed at rank zero. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRawReplacementProgram
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticJointApplicationBounds
 ArithmeticFusedZeroHead ArithmeticFusedZeroReplaySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticBinderSkeletonSyntax ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticFactTransport.
Module ArithmeticBinderSkeletonLower.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram
 ArithmeticFusedZeroReplaySyntax.ArithmeticFusedZeroReplaySyntax.

Import ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticBinderSkeletonSyntax.ArithmeticBinderSkeletonSyntax.
Local Ltac recursive_at clause j op args name :=
 match goal with |-derives (?F::?C) _=>pose proof (recursive_premise _ clause _ _ _ _ _ j (slot op) args ltac:(cbn;lia) eq_refl (here C F)) as name end.
Local Ltac external_at clause j op args name :=
 match goal with |-derives (?F::?C) _=>pose proof (external_premise _ clause _ _ _ _ _ j op args ltac:(cbn;lia) eq_refl (here C F)) as name end.
Local Ltac argument_at clause args seen j name :=
 match goal with |-derives (?F::?C) _=>pose proof (argument _ clause _ _ _ _ (slot Replace) args seen j eq_refl (here C F)) as name;cbn [nth] in name end.
Definition headroom G P r n E t u (H:derives G (replaced P r n E t u)):derives G (Le (query Replace [Zero;n;E;t;u]) (worker_bound P)).
Proof. eapply transitive;[apply cheaper|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact H]. Defined.
Local Ltac enter G P X r n E t u M C I K BC len cl src outp HM HC PI MK Q ET:=
 let cap:=constr:(worker_bound P) in
 let PM:=fresh "models" in pose proof (push len cap G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM;
 let PC:=fresh "closed" in pose proof (push len cap G _ C) as PC;unfold raise in PC;rewrite closed_rename in PC;
 let PP:=fresh "steps" in pose proof (push len cap G _ I) as PP;unfold raise in PP;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PP;
 let PK:=fresh "kept" in pose proof (push len cap G _ K) as PK;unfold raise in PK;rewrite member_rename in PK;
 let PH:=fresh "bound" in pose proof (push len cap G _ BC) as PH;unfold raise in PH;cbn [rename_formula] in PH;unfold query in PH;rewrite ArithmeticCallSyntax.invoke_rename in PH;
 unfold branch,raise;rewrite replaced_rename;
 let args:=constr:([Var 0;Var 1;Var 2;src;outp]) in let seen:=constr:([r;n;E;t;u]) in
 let EN:=fresh "scope" in let EE:=fresh "env" in let EU:=fresh "output" in
 argument_at cl args seen 1 EN;argument_at cl args seen 2 EE;argument_at cl args seen 3 ET;argument_at cl args seen 4 EU;
 match goal with |-derives (?F::?J) _=>pose proof (under J F _ PM) as HM;pose proof (under J F _ PC) as HC;pose proof (under J F _ PP) as PI;
 assert (MK:derives (F::J) (member (up len X) src)) by (eapply member_eq;[apply symmetry;exact ET|apply under;exact PK]);
 let correspondence:=fresh "fields" in assert (correspondence:ArithmeticFactTransport.fields (F::J) [Zero;Var 1;Var 2;src;outp] [Zero;up len n;up len E;up len t;up len u])
 by (split;[apply eq_reflexivity|repeat (split;[assumption|]);exact tt]);
 assert (Q:derives (F::J) (Le (query Replace [Zero;Var 1;Var 2;src;outp]) (worker_bound (up_parameters len P))))
 by (eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ _ _ _ correspondence)|apply under;exact PH]);
 eapply ArithmeticFactTransport.transport;[exact correspondence|] end.
Definition take_product G X a b (H:derives G (tests X a b)) := and_left _ _ _ H.
Definition take_lambda G X a b (H:derives G (tests X a b)) := and_left _ _ _ (and_right _ _ _ H).
Local Ltac parameters len G P:=apply under;apply (ArithmeticClauseAssignments.variable_bound len (worker_bound P) G);lia.
Definition step G P X t r n E u (M:derives G (conditions P)) (C:derives G (closed (worker_bound P) X))
 (I:derives G (ArithmeticInductionSyntax.before (property P X) t)) (K:derives G (member X t)) (H:derives G (replaced P r n E t u)):
 derives G (replaced P Zero n E t u).
Proof.
 pose proof (headroom _ _ _ _ _ _ _ H) as BC.
 eapply (ArithmeticHereditaryFacts.cases _ Replace (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) [r;n;E;t;u]);
 [|exact (worker_model _ _ M)|exact H].
 split.
 { enter G P X r n E t u M C I K BC 4 replace_sort (unary TSort (Var 3)) (unary TSort (Var 3)) HM HC PI MK Q ET.
 external_at replace_sort 0 Scope [Var 1;unary TSort (Var 3)] SC.
 eapply ArithmeticHereditaryConstructors.replace_sort;[exact (worker_model _ _ HM)|exact SC|exact Q]. }
 split.
 { enter G P X r n E t u M C I K BC 6 replace_variable (unary TVar (Var 3)) (Var 5) HM HC PI MK Q ET.
 recursive_at replace_variable 0 EnvGet [Var 2;Var 4;Var 5] GT;external_at replace_variable 0 Natural [Var 3;Var 4] NI.
 eapply ArithmeticHereditaryConstructors.replace_variable;[exact (worker_model _ _ HM)|exact GT|exact NI|exact Q]. }
 Local Ltac binder G P X r n E t u M C I K BC tag which ctor:=
 let HM:=fresh "HM" in let HC:=fresh "HC" in let PI:=fresh "PI" in let MK:=fresh "MK" in let Q:=fresh "Q" in let ET:=fresh "ET" in let RV:=fresh "RV" in let SH:=fresh "SH" in let RB:=fresh "RB" in
 enter G P X r n E t u M C I K BC 8 (replace_binder tag) (binary tag (Var 3) (Var 4)) (binary tag (Var 5) (Var 6)) HM HC PI MK Q ET;
 recursive_at (replace_binder tag) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] RV;
 recursive_at (replace_binder tag) 1 EnvShift [Var 2;Var 7] SH;
 recursive_at (replace_binder tag) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] RB;
 let B1:=fresh "smallLeft" in let B2:=fresh "smallRight" in
 match goal with |- derives ?J _ => assert (B1:derives J (Le (Var 3) (worker_bound (up_parameters 8 P)))) by (parameters 8 G P) end;
 match goal with |- derives ?J _ => assert (B2:derives J (Le (Var 4) (worker_bound (up_parameters 8 P)))) by (parameters 8 G P) end;
 let Both:=fresh "parts" in pose proof (imp_elim _ _ _ (which _ _ _ _ (check _ _ _ _ _ HC B1 B2)) MK) as Both;
 eapply ctor;[exact (worker_model _ _ HM)|
 eapply use;[eapply child;[exact PI|eapply right_equality;[exact ET|apply first_bound]]|eapply and_left;exact Both|exact RV]|exact SH|
 eapply use;[eapply child;[exact PI|eapply right_equality;[exact ET|apply second_bound]]|eapply and_right;exact Both|exact RB]|exact Q].
 split;[binder G P X r n E t u M C I K BC TPi take_product ArithmeticHereditaryConstructors.replace_product|].
 split;[binder G P X r n E t u M C I K BC TLam take_lambda ArithmeticHereditaryConstructors.replace_lambda|].
 split;[|exact tt].
 enter G P X r n E t u M C I K BC 8 replace_application (binary TApp (Var 3) (Var 4)) (Var 7) HM HC PI MK Q ET.
 apply false_elim.
 match goal with |- derives ?J _ => assert (B1:derives J (Le (Var 3) (worker_bound (up_parameters 8 P)))) by (parameters 8 G P) end.
 match goal with |- derives ?J _ => assert (B2:derives J (Le (Var 4) (worker_bound (up_parameters 8 P)))) by (parameters 8 G P) end.
 eapply imp_elim;[do 2 eapply and_right;exact (check _ _ _ _ _ HC B1 B2)|exact MK].
Defined.
Definition at_step G P X t (M:derives G (conditions P)) (C:derives G (closed (worker_bound P) X))
 (I:derives G (ArithmeticInductionSyntax.before (property P X) t)):derives G (at_code P X t).
Proof.
 pose proof (push 4 (worker_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (worker_bound P) G _ C) as PC;unfold raise in PC;rewrite closed_rename in PC.
 pose proof (push 4 (worker_bound P) G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro;eapply step;[do 2 apply under;exact PM|do 2 apply under;exact PC|do 2 apply under;exact PI|apply under;apply here|apply here].
Defined.
Theorem lower G P X t r n E u (M:derives G (conditions P)) (C:derives G (closed (worker_bound P) X)) (K:derives G (member X t))
 (H:derives G (replaced P r n E t u)):derives G (replaced P Zero n E t u).
Proof.
 assert (all:derives G (All (property P X))).
 { apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM;pose proof (renaming _ _ Datatypes.S C) as PC;rewrite closed_rename in PC;
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PC|rewrite <-past_property;apply here]. }
 pose proof (all_elim _ _ t all) as A;rewrite property_inst in A;exact (use _ _ _ _ _ _ _ _ A K H).
Qed.
End ArithmeticBinderSkeletonLower.
Print Assumptions ArithmeticBinderSkeletonLower.lower.
