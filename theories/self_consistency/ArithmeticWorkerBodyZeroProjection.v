(** A successful Apply at zero rebuilds the original application. Strong
    induction on its source code carries every successful zero-rank Replace
    through the binder shifts into the ordinary raw-replacement program. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticInductionSyntax
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax
 ArithmeticFactTransport ArithmeticCallSyntax ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors
 ArithmeticSharedEnvironmentAgreement ArithmeticWorkerBodyZeroSyntax.
Module ArithmeticWorkerBodyZeroProjection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticWorkerBodyZeroSyntax.ArithmeticWorkerBodyZeroSyntax.

Ltac argument_at r op args qs i label :=
 match goal with |-derives (?F :: ?C) _=>
  let A:=constr:(here C F) in
  pose proof (argument _ r _ _ _ _ (slot op) args qs i eq_refl A) as label;cbn [nth] in label end.
Ltac recursive_at r j op args label :=
 match goal with |-derives (?F :: ?C) _=>
  pose proof (recursive_premise _ r _ _ _ _ _ j (slot op) args ltac:(cbn;lia) eq_refl (here C F)) as label end.
Ltac external_at r j op args label :=
 match goal with |-derives (?F :: ?C) _=>
  pose proof (external_premise _ r _ _ _ _ _ j op args ltac:(cbn;lia) eq_refl (here C F)) as label end.

Definition apply_zero G W R d H n f u v (HM:derives G (ArithmeticHereditaryFacts.model W R d H (Succ W)))
 (HF:derives G (ArithmeticHereditaryFacts.fact H (Succ W) Apply [Zero;n;f;u;v])) : derives G (Eq v (binary TApp f u)).
Proof.
 eapply (ArithmeticHereditaryFacts.cases _ Apply W R d H (Succ W) [Zero;n;f;u;v]);[|exact HM|exact HF].
 split;[|].
 { unfold branch,raise;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
   let args:=constr:([Var 0;Var 1;unary TSort (Var 2);Var 3;binary TApp (unary TSort (Var 2)) (Var 3)]) in
   argument_at (apply_leaf TSort) Apply args [Zero;n;f;u;v] 2 EF;
   argument_at (apply_leaf TSort) Apply args [Zero;n;f;u;v] 3 EU;
   argument_at (apply_leaf TSort) Apply args [Zero;n;f;u;v] 4 EV;
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|].
 { unfold branch,raise;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
   let args:=constr:([Var 0;Var 1;unary TVar (Var 2);Var 3;binary TApp (unary TVar (Var 2)) (Var 3)]) in
   argument_at (apply_leaf TVar) Apply args [Zero;n;f;u;v] 2 EF;
   argument_at (apply_leaf TVar) Apply args [Zero;n;f;u;v] 3 EU;
   argument_at (apply_leaf TVar) Apply args [Zero;n;f;u;v] 4 EV;
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|].
 { unfold branch,raise;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
   let args:=constr:([Var 0;Var 1;binary TPi (Var 2) (Var 3);Var 4;binary TApp (binary TPi (Var 2) (Var 3)) (Var 4)]) in
   argument_at (apply_node TPi) Apply args [Zero;n;f;u;v] 2 EF;
   argument_at (apply_node TPi) Apply args [Zero;n;f;u;v] 3 EU;
   argument_at (apply_node TPi) Apply args [Zero;n;f;u;v] 4 EV;
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|].
 { unfold branch,raise;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
   let args:=constr:([Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 4;binary TApp (binary TApp (Var 2) (Var 3)) (Var 4)]) in
   argument_at (apply_node TApp) Apply args [Zero;n;f;u;v] 2 EF;
   argument_at (apply_node TApp) Apply args [Zero;n;f;u;v] 3 EU;
   argument_at (apply_node TApp) Apply args [Zero;n;f;u;v] 4 EV;
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|exact tt]. unfold branch,raise;cbn [rename_formula].
 argument_at apply_beta Apply [Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5] [Zero;n;f;u;v] 0 ER.
 apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|exact ER].
Defined.

Definition rank_zero G W H r n E t u (Z:derives G (Eq r Zero))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ W) Replace [r;n;E;t;u])) : derives G (hered W H n E t u).
Proof. eapply ArithmeticFactTransport.transport;[|exact F];split;[exact Z|repeat (split;[apply eq_reflexivity|]);exact tt]. Defined.

Definition point_step G W R d H T n E t u (MH:derives G (ArithmeticHereditaryFacts.model W R d H (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model W R d T (Succ W)))
 (I:derives G (ArithmeticInductionSyntax.before (property W H T) t)) (F:derives G (hered W H n E t u)) :
 derives G (raw W T n E t u).
Proof.
 pose proof (transitive _ _ _ _ (capacity G n E t u Zero) (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ F))) as BC.
 eapply (ArithmeticHereditaryFacts.cases _ Replace W R d H (Succ W) [Zero;n;E;t;u]);[|exact MH|exact F].
 split;[|].
 { pose proof (push 4 W G _ BC) as PC;unfold raise in PC;cbn [rename_formula] in PC;unfold ArithmeticRawReplacementProgram.query in PC;rewrite ArithmeticCallSyntax.invoke_rename in PC.
   pose proof (push 4 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
   pose proof (push 4 W G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
   pose proof (push 4 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
   unfold branch,raise,raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term].
   let args:=constr:([Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)]) in
   argument_at replace_sort Replace args [Zero;n;E;t;u] 0 ER;
   argument_at replace_sort Replace args [Zero;n;E;t;u] 1 EN;
   argument_at replace_sort Replace args [Zero;n;E;t;u] 2 EE;
   argument_at replace_sort Replace args [Zero;n;E;t;u] 3 ET;
   argument_at replace_sort Replace args [Zero;n;E;t;u] 4 EU.
   cbn [up rename_term] in ER.
   match goal with |-derives ?Ctx _=>assert (fields:ArithmeticFactTransport.fields Ctx [Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)]
    [up 4 n;up 4 E;up 4 t;up 4 u]) by (repeat (split;[assumption|]);exact tt) end.
   eapply ArithmeticFactTransport.transport;[exact fields|].
   match goal with |-derives ?Ctx _=>assert (cap:derives Ctx (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace
    [Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)]) (up 4 W))) by
    (eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ Scope _ _ fields)|apply under;exact PC]) end.
   external_at replace_sort 0 Scope [Var 1;unary TSort (Var 3)] scope.
   eapply ArithmeticRawReplacementConstructors.replace_sort;[apply under;exact PT|exact scope|exact cap]. }
 split;[|].
 { pose proof (push 6 W G _ BC) as PC;unfold raise in PC;cbn [rename_formula] in PC;unfold ArithmeticRawReplacementProgram.query in PC;rewrite ArithmeticCallSyntax.invoke_rename in PC.
   pose proof (push 6 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
   pose proof (push 6 W G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
   pose proof (push 6 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
   unfold branch,raise,raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term].
   let args:=constr:([Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5]) in
   argument_at replace_variable Replace args [Zero;n;E;t;u] 0 ER;
   argument_at replace_variable Replace args [Zero;n;E;t;u] 1 EN;
   argument_at replace_variable Replace args [Zero;n;E;t;u] 2 EE;
   argument_at replace_variable Replace args [Zero;n;E;t;u] 3 ET;
   argument_at replace_variable Replace args [Zero;n;E;t;u] 4 EU.
   cbn [up rename_term] in ER.
   match goal with |-derives ?Ctx _=>assert (fields:ArithmeticFactTransport.fields Ctx [Var 1;Var 2;unary TVar (Var 3);Var 5]
    [up 6 n;up 6 E;up 6 t;up 6 u]) by (repeat (split;[assumption|]);exact tt) end.
   eapply ArithmeticFactTransport.transport;[exact fields|].
   match goal with |-derives ?Ctx _=>assert (cap:derives Ctx (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace
    [Var 1;Var 2;unary TVar (Var 3);Var 5]) (up 6 W))) by
    (eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ Scope _ _ fields)|apply under;exact PC]) end.
   external_at replace_variable 0 Natural [Var 3;Var 4] num.
   recursive_at replace_variable 0 EnvGet [Var 2;Var 4;Var 5] get.
   eapply ArithmeticRawReplacementConstructors.replace_variable;[apply under;exact PT| |exact num|exact cap].
   eapply (ArithmeticSharedEnvironmentAgreement.get_preserved _ true false);[apply under;exact PH|apply under;exact PT|exact get]. }
 split;[|].
 { pose proof (push 8 W G _ BC) as PC;unfold raise in PC;cbn [rename_formula] in PC;unfold ArithmeticRawReplacementProgram.query in PC;rewrite ArithmeticCallSyntax.invoke_rename in PC.
   pose proof (push 8 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
   pose proof (push 8 W G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
   pose proof (push 8 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
   unfold branch,raise,raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term].
   let args:=constr:([Var 0;Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)]) in
   argument_at (replace_binder TPi) Replace args [Zero;n;E;t;u] 0 ER;
   argument_at (replace_binder TPi) Replace args [Zero;n;E;t;u] 1 EN;
   argument_at (replace_binder TPi) Replace args [Zero;n;E;t;u] 2 EE;
   argument_at (replace_binder TPi) Replace args [Zero;n;E;t;u] 3 ET;
   argument_at (replace_binder TPi) Replace args [Zero;n;E;t;u] 4 EU.
   cbn [up rename_term] in ER.
   match goal with |-derives ?Ctx _=>assert (fields:ArithmeticFactTransport.fields Ctx [Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)]
    [up 8 n;up 8 E;up 8 t;up 8 u]) by (repeat (split;[assumption|]);exact tt) end.
   eapply ArithmeticFactTransport.transport;[exact fields|].
   match goal with |-derives ?Ctx _=>assert (cap:derives Ctx (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace
    [Var 1;Var 2;binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)]) (up 8 W))) by
    (eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ Scope _ _ fields)|apply under;exact PC]) end.
   recursive_at (replace_binder TPi) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   pose proof (use _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ (under _ _ _ PI) (right_equality _ _ _ _ ET
    (ArithmeticBinaryConstructors.first_bound _ TPi (Var 3) (Var 4)))) (rank_zero _ _ _ _ _ _ _ _ ER first_child)) as left.
   recursive_at (replace_binder TPi) 1 EnvShift [Var 2;Var 7] shifted_env.
   recursive_at (replace_binder TPi) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] second_child.
   pose proof (use _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ (under _ _ _ PI) (right_equality _ _ _ _ ET
    (ArithmeticBinaryConstructors.second_bound _ TPi (Var 3) (Var 4)))) (rank_zero _ _ _ _ _ _ _ _ ER second_child)) as right.
   eapply ArithmeticRawReplacementConstructors.replace_product;[apply under;exact PT|exact left| |exact right|exact cap].
   eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ true false);[apply under;exact PH|apply under;exact PT|exact shifted_env]. }
 split;[|].
 { pose proof (push 8 W G _ BC) as PC;unfold raise in PC;cbn [rename_formula] in PC;unfold ArithmeticRawReplacementProgram.query in PC;rewrite ArithmeticCallSyntax.invoke_rename in PC.
   pose proof (push 8 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
   pose proof (push 8 W G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
   pose proof (push 8 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
   unfold branch,raise,raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term].
   let args:=constr:([Var 0;Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]) in
   argument_at (replace_binder TLam) Replace args [Zero;n;E;t;u] 0 ER;
   argument_at (replace_binder TLam) Replace args [Zero;n;E;t;u] 1 EN;
   argument_at (replace_binder TLam) Replace args [Zero;n;E;t;u] 2 EE;
   argument_at (replace_binder TLam) Replace args [Zero;n;E;t;u] 3 ET;
   argument_at (replace_binder TLam) Replace args [Zero;n;E;t;u] 4 EU.
   cbn [up rename_term] in ER.
   match goal with |-derives ?Ctx _=>assert (fields:ArithmeticFactTransport.fields Ctx [Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]
    [up 8 n;up 8 E;up 8 t;up 8 u]) by (repeat (split;[assumption|]);exact tt) end.
   eapply ArithmeticFactTransport.transport;[exact fields|].
   match goal with |-derives ?Ctx _=>assert (cap:derives Ctx (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace
    [Var 1;Var 2;binary TLam (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]) (up 8 W))) by
    (eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ Scope _ _ fields)|apply under;exact PC]) end.
   recursive_at (replace_binder TLam) 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   pose proof (use _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ (under _ _ _ PI) (right_equality _ _ _ _ ET
    (ArithmeticBinaryConstructors.first_bound _ TLam (Var 3) (Var 4)))) (rank_zero _ _ _ _ _ _ _ _ ER first_child)) as left.
   recursive_at (replace_binder TLam) 1 EnvShift [Var 2;Var 7] shifted_env.
   recursive_at (replace_binder TLam) 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] second_child.
   pose proof (use _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ (under _ _ _ PI) (right_equality _ _ _ _ ET
    (ArithmeticBinaryConstructors.second_bound _ TLam (Var 3) (Var 4)))) (rank_zero _ _ _ _ _ _ _ _ ER second_child)) as right.
   eapply ArithmeticRawReplacementConstructors.replace_lambda;[apply under;exact PT|exact left| |exact right|exact cap].
   eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ true false);[apply under;exact PH|apply under;exact PT|exact shifted_env]. }
 split;[|].
 { pose proof (push 8 W G _ BC) as PC;unfold raise in PC;cbn [rename_formula] in PC;unfold ArithmeticRawReplacementProgram.query in PC;rewrite ArithmeticCallSyntax.invoke_rename in PC.
   pose proof (push 8 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
   pose proof (push 8 W G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
   pose proof (push 8 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
   unfold branch,raise,raw;rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term].
   let args:=constr:([Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]) in
   argument_at replace_application Replace args [Zero;n;E;t;u] 0 ER;
   argument_at replace_application Replace args [Zero;n;E;t;u] 1 EN;
   argument_at replace_application Replace args [Zero;n;E;t;u] 2 EE;
   argument_at replace_application Replace args [Zero;n;E;t;u] 3 ET;
   argument_at replace_application Replace args [Zero;n;E;t;u] 4 EU.
   cbn [up rename_term] in ER.
   match goal with |-derives ?Ctx _=>assert (fields:ArithmeticFactTransport.fields Ctx [Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]
    [up 8 n;up 8 E;up 8 t;up 8 u]) by (repeat (split;[assumption|]);exact tt) end.
   eapply ArithmeticFactTransport.transport;[exact fields|].
   match goal with |-derives ?Ctx _=>assert (cap:derives Ctx (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace
    [Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]) (up 8 W))) by
    (eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ Scope _ _ fields)|apply under;exact PC]) end.
   recursive_at replace_application 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] first_child.
   pose proof (use _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ (under _ _ _ PI) (right_equality _ _ _ _ ET
    (ArithmeticBinaryConstructors.first_bound _ TApp (Var 3) (Var 4)))) (rank_zero _ _ _ _ _ _ _ _ ER first_child)) as left.
   recursive_at replace_application 1 Replace [Var 0;Var 1;Var 2;Var 4;Var 6] second_child.
   recursive_at replace_application 2 Apply [Var 0;Var 1;Var 5;Var 6;Var 7] application.
   pose proof (use _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ (under _ _ _ PI) (right_equality _ _ _ _ ET
    (ArithmeticBinaryConstructors.second_bound _ TApp (Var 3) (Var 4)))) (rank_zero _ _ _ _ _ _ _ _ ER second_child)) as right.
   match goal with |-derives ?Ctx _=>assert (AP:derives Ctx (ArithmeticHereditaryFacts.fact (up 8 H) (Succ (up 8 W)) Apply [Zero;Var 1;Var 5;Var 6;Var 7])) by
     (eapply ArithmeticFactTransport.transport;[|exact application];split;[exact ER|repeat (split;[apply eq_reflexivity|]);exact tt]) end.
   pose proof (apply_zero _ _ _ _ _ _ _ _ _ (under _ _ _ PH) AP) as V.
   match goal with |-derives ?Ctx _=>assert (eqs:ArithmeticFactTransport.fields Ctx [Var 1;Var 2;binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)]
    [Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7]) by
     (do 3 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact V|exact tt]) end.
   eapply ArithmeticFactTransport.transport;[exact eqs|].
   eapply ArithmeticRawReplacementConstructors.replace_application;[apply under;exact PT|exact left|exact right|].
   eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ Scope _ _ eqs)|exact cap]. }
 exact tt.
Defined.
Definition at_step G W R d H T t (MH:derives G (ArithmeticHereditaryFacts.model W R d H (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model W R d T (Succ W)))
 (I:derives G (ArithmeticInductionSyntax.before (property W H T) t)) : derives G (at_code W H T t).
Proof.
 pose proof (push 3 W G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
 pose proof (push 3 W G _ MT) as PT;unfold raise in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
 pose proof (push 3 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply point_step;[relax PH|relax PT|relax PI|apply here].
Defined.
Definition project G W R d H T n E t u (MH:derives G (ArithmeticHereditaryFacts.model W R d H (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model W R d T (Succ W))) (F:derives G (hered W H n E t u)) :
 derives G (raw W T n E t u).
Proof.
 assert (all:derives G (All (property W H T))).
 { apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|].
   pose proof (renaming _ _ S MH) as PH;rewrite ArithmeticHereditaryFacts.model_rename in PH.
   pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
   apply all_intro,imp_intro;eapply at_step;[relax PH|relax PT|].
   rewrite <-past_property;apply here. }
 pose proof (all_elim _ _ t all) as X;rewrite property_inst in X;exact (use _ _ _ _ _ _ _ _ X F).
Defined.
End ArithmeticWorkerBodyZeroProjection.
Print Assumptions ArithmeticWorkerBodyZeroProjection.apply_zero.
Print Assumptions ArithmeticWorkerBodyZeroProjection.project.
