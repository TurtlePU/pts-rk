(** A normal raw output determines the actual hereditary run at rank zero.
    Every recursive call is on a strict child of the small raw input, and
    atomic normality supplies the missing hereditary application clause. *)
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
Module ArithmeticFusedZeroReplay.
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

Module Ranked.
Import ArithmeticFusedZeroReplaySyntax.Ranked.
Local Ltac recursive_at clause j op args name :=
 match goal with |-derives (?F::?C) _=>
 pose proof (recursive_premise _ clause _ _ _ _ _ j (slot op) args ltac:(cbn;lia) eq_refl (here C F)) as name end.
Local Ltac external_at clause j op args name :=
 match goal with |-derives (?F::?C) _=>
 pose proof (external_premise _ clause _ _ _ _ _ j op args ltac:(cbn;lia) eq_refl (here C F)) as name end.
Local Ltac argument_at clause args seen j name :=
 match goal with |-derives (?F::?C) _=>
 pose proof (argument _ clause _ _ _ _ (slot Replace) args seen j eq_refl (here C F)) as name;
 cbn [nth] in name end.

(** Work in the chosen clause instance, aligning the four raw fields once. *)
Local Ltac enter r G P W T U n E t u M I N BC len clause src outp HM PI NV Q ET :=
 let PM:=fresh "pmodels" in pose proof (push len W G _ M) as PM;
 unfold raise in PM;rewrite models_rename in PM;
 let PP:=fresh "pinduction" in pose proof (push len W G _ I) as PP;
 unfold raise in PP;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PP;
 let PN:=fresh "pnormal" in pose proof (push len W G _ N) as PN;
 unfold raise in PN;rewrite normal_rename in PN;
 let PC:=fresh "pcap" in pose proof (push len W G _ BC) as PC;
 unfold raise in PC;cbn [rename_formula] in PC;unfold ArithmeticHereditaryProgram.query in PC;rewrite ArithmeticCallSyntax.invoke_rename in PC;
 unfold branch,raise;rewrite replaced_rename;
 let args:=constr:([Var 0;Var 1;src;outp]) in let seen:=constr:([n;E;t;u]) in
 let EN:=fresh "scope_eq" in let EE:=fresh "env_eq" in let EU:=fresh "out_eq" in
 argument_at clause args seen 0 EN;argument_at clause args seen 1 EE;argument_at clause args seen 2 ET;argument_at clause args seen 3 EU;
 match goal with |-derives (?F::?C) _=>
 pose proof (under C F _ PM) as HM;pose proof (under C F _ PP) as PI;
 assert (NV:derives (F::C) (normal (up_parameters len P) (Var 0) outp)) by
 (eapply ArithmeticFactTransport.transport;[|apply under;exact PN];
 split;[apply symmetry;exact EN|split;[apply symmetry;exact EU|exact tt]]);
 let fields:=fresh "correspond" in
 assert (fields:ArithmeticFactTransport.fields (F::C) [up len r;Var 0;Var 1;src;outp]
 [up len r;up len n;up len E;up len t;up len u]) by
 (split;[apply eq_reflexivity|repeat (split;[assumption|]);exact tt]);
 assert (Q:derives (F::C) (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
 [up len r;Var 0;Var 1;src;outp]) (worker_bound (up_parameters len P)))) by
 (eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal _ _ _ _ fields)|apply under;exact PC]);
 eapply ArithmeticFactTransport.transport;[exact fields|]
 end.

Definition point_step r G P W T U t n E u (BR:derives G (Le r W)) (M:derives G (models P W T U))
 (I:derives G (ArithmeticInductionSyntax.before (property r P W T) t)) (F:derives G (raw W T n E t u))
 (N:derives G (normal P n u)):derives G (replaced P r n E t u).
Proof.
 pose proof (ArithmeticFusedZeroReplaySyntax.Ranked.capacity r _ _ _ _ _ _ _ _ _ BR M F) as BC.
 eapply (ArithmeticRawReplacementProgram.cases _ Replace W (syntax_table P) (Succ (syntax_bound P)) T (Succ W) [n;E;t;u]);
 [|eapply and_left;eapply and_right;exact M|exact F].
 split;[|].
 { enter r G P W T U n E t u M I N BC 3 sort_rule (unary TSort (Var 2)) (unary TSort (Var 2)) HM PI NV Q ET.
   external_at sort_rule 0 Scope [Var 0;unary TSort (Var 2)] SC.
   eapply ArithmeticHereditaryConstructors.replace_sort;[eapply worker_model;eapply and_left;exact HM|exact SC|exact Q]. }
 split;[|].
 { enter r G P W T U n E t u M I N BC 5 variable_rule (unary TVar (Var 2)) (Var 4) HM PI NV Q ET.
   recursive_at variable_rule 0 Get [Var 1;Var 3;Var 4] GT.
   external_at variable_rule 0 Natural [Var 2;Var 3] NI.
   eapply ArithmeticHereditaryConstructors.replace_variable;[eapply worker_model;eapply and_left;exact HM|
   eapply ArithmeticFusedZeroReplaySyntax.get;[exact HM|exact GT]|exact NI|exact Q]. }
 Local Ltac descend M I ET tag leftN rightN leftRaw rightRaw X Y :=
 pose proof (use _ _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ _ I (right_equality _ _ _ _ ET
   (first_bound _ tag (Var 2) (Var 3)))) leftRaw leftN) as X;
 pose proof (use _ _ _ _ _ _ _ _ _ (child _ _ _ _ _ _ _ I (right_equality _ _ _ _ ET
   (second_bound _ tag (Var 2) (Var 3)))) rightRaw rightN) as Y.
 Local Ltac binder r G P W T U n E t u M I N BC branchKind tag mode ctor :=
 let HM:=fresh "models" in let PI:=fresh "prior" in let NV:=fresh "normal_value" in let Q:=fresh "head" in let ET:=fresh "subject_eq" in
 let NL:=fresh "normal_domain" in let NR:=fresh "normal_body" in let RL:=fresh "raw_domain" in let RR:=fresh "raw_body" in let SF:=fresh "raw_shift" in let L:=fresh "domain" in let R:=fresh "body" in
 let cl:=constr:(binder_rule branchKind) in
 enter r G P W T U n E t u M I N BC 7 cl (binary tag (Var 2) (Var 3)) (binary tag (Var 4) (Var 5)) HM PI NV Q ET;
 recursive_at cl 0 Replace [Var 0;Var 1;Var 2;Var 4] RL;
 recursive_at cl 1 Map [Var 1;Var 6] SF;
 recursive_at cl 2 Replace [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] RR;
 pose proof (ArithmeticFusedZeroHead.first _ _ mode _ _ _ (and_left _ _ _ HM) NV) as NL;
 pose proof (ArithmeticFusedZeroHead.second _ _ mode _ _ _ (and_left _ _ _ HM) NV) as NR;
 descend HM PI ET tag NL NR RL RR L R;
 eapply ctor;[eapply worker_model;eapply and_left;exact HM|exact L|eapply shifted;[exact HM|exact SF]|exact R|exact Q].
 split;[binder r G P W T U n E t u M I N BC false TPi PiNode ArithmeticHereditaryConstructors.replace_product|].
 split;[binder r G P W T U n E t u M I N BC true TLam LamNode ArithmeticHereditaryConstructors.replace_lambda|].
 split;[|exact tt].
 enter r G P W T U n E t u M I N BC 6 application_rule (binary TApp (Var 2) (Var 3)) (binary TApp (Var 4) (Var 5)) HM PI NV Q ET.
 recursive_at application_rule 0 Replace [Var 0;Var 1;Var 2;Var 4] RL.
 recursive_at application_rule 1 Replace [Var 0;Var 1;Var 3;Var 5] RR.
 pose proof (ArithmeticFusedZeroHead.first _ _ AppNode _ _ _ (and_left _ _ _ HM) NV) as NL.
 pose proof (ArithmeticFusedZeroHead.second _ _ AppNode _ _ _ (and_left _ _ _ HM) NV) as NR.
 descend HM PI ET TApp NL NR RL RR L R.
 eapply ArithmeticHereditaryConstructors.replace_application;[eapply worker_model;eapply and_left;exact HM|exact L|exact R| |exact Q].
 eapply ArithmeticFusedZeroHead.from_head;[eapply and_left;exact HM|eapply and_left;exact (ArithmeticFusedZeroHead.children _ _ AppNode _ _ _ (and_left _ _ _ HM) NV)|].
 eapply transitive;[|do 3 eapply and_right;exact HM].
 pose proof (push 6 W G _ BR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
 eapply ArithmeticJointApplicationBounds.apply_bound;[apply under;exact PR| | | |apply ArithmeticJointApplicationBounds.node_bound];
 apply under;match goal with |-derives _ (Le (Var ?j) _) => exact (ArithmeticClauseAssignments.variable_bound 6 W G j ltac:(lia)) end.
Defined.
Definition at_step r G P W T U t (BR:derives G (Le r W)) (M:derives G (models P W T U))
 (I:derives G (ArithmeticInductionSyntax.before (property r P W T) t)):derives G (at_code r P W T t).
Proof.
 pose proof (push 3 W G _ BR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
 pose proof (push 3 W G _ M) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 W G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_rename in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply point_step;
 [relax PR|relax PM|relax PI|apply under,here|apply here].
Defined.
Definition with_table r G P W T U t n E u (BR:derives G (Le r W)) (M:derives G (models P W T U))
 (F:derives G (raw W T n E t u)) (N:derives G (normal P n u)):derives G (replaced P r n E t u).
Proof.
 assert (all:derives G (All (property r P W T))).
 { apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|].
   pose proof (renaming _ _ Datatypes.S BR) as PR;cbn [rename_formula] in PR.
   pose proof (renaming _ _ Datatypes.S M) as PM;rewrite models_rename in PM.
   apply all_intro,imp_intro;eapply at_step;[relax PR|relax PM|rewrite <-past_property;apply here]. }
 pose proof (all_elim _ _ t all) as A;rewrite property_inst in A;exact (use _ _ _ _ _ _ _ _ _ A F N).
Defined.
Definition replay r G P W T t n E u (BR:derives G (Le r W)) (M:derives G (conditions P)) (MR:derives G (raw_model P W T))
 (B:derives G (Le (ArithmeticJointApplicationBounds.limit W) (worker_bound P)))
 (F:derives G (raw W T n E t u)) (N:derives G (normal P n u)):derives G (replaced P r n E t u).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S BR) as PRank;cbn [rename_formula] in PRank.
 pose proof (renaming _ _ Datatypes.S MR) as PR;unfold raw_model in PR;rewrite ArithmeticRawReplacementProgram.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S B) as PB;cbn [rename_formula] in PB;rewrite ArithmeticJointApplicationBounds.limit_rename in PB.
 pose proof (renaming _ _ Datatypes.S F) as PF;unfold raw in PF;rewrite ArithmeticRawReplacementProgram.fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (renaming _ _ Datatypes.S N) as PN;rewrite normal_rename in PN.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (Succ (worker_bound P)))|].
 unfold shift_formula;rewrite replaced_rename.
 eapply (with_table _ _ (rename_parameters Datatypes.S P) (shift_term W) (shift_term T) (Var 0));[relax PRank| |relax PF|relax PN].
 apply and_intro;[relax PM|apply and_intro;[relax PR|apply and_intro;[eapply and_right;apply here|relax PB]]].
Defined.
End Ranked.

Definition point_step G P W T U t n E u:=Ranked.point_step Zero G P W T U t n E u (zero G W).
Definition at_step G P W T U t:=Ranked.at_step Zero G P W T U t (zero G W).
Definition with_table G P W T U t n E u:=Ranked.with_table Zero G P W T U t n E u (zero G W).
Definition replay G P W T t n E u:=Ranked.replay Zero G P W T t n E u (zero G W).
End ArithmeticFusedZeroReplay.
Print Assumptions ArithmeticFusedZeroReplay.Ranked.replay.
Print Assumptions ArithmeticFusedZeroReplay.replay.
