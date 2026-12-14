(** Uniform downward replay at rank one, including arbitrary genuine
    contractions. A bounded induction follows the old term and its
    annotations. Its common finite carrier depends only on the visible data. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornCases
 ArithmeticWorkerBodyZeroProjection ArithmeticFusedZeroBinderBudget ArithmeticFusedRankOneEnvironmentReplay ArithmeticFusedRankOneReplaySyntax
 ArithmeticFusedRankOneReplayCases ArithmeticFusedRankOneApplyReplay.
Module ArithmeticFusedRankOneReentry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticFusedRankOneReplaySyntax.ArithmeticFusedRankOneReplaySyntax.
Lemma property_ren S N m f :rename_formula (lift_rename f) (property S N m)=property (rename_parameters f S) (rename_parameters f N) (rename_term f m).
Proof. unfold property;rewrite row_ren,!parameters_shift,rename_shift;reflexivity. Qed.
Definition fixed G S r n E t v (Q:derives G (Eq r (Succ Zero))) (R:derives G (replaced S r n E t v)):derives G (replaced S (Succ Zero) n E t v).
Proof. eapply ArithmeticFactTransport.transport;[|exact R];split;[exact Q|repeat (split;[apply eq_reflexivity|]);exact tt]. Defined.
Local Ltac enter_rule ctx S N m T t d n k E v M I H h cl shape outp MM II HH ER ET :=
 let W:=constr:(worker_bound S) in
 let PM:=fresh "pmodels" in pose proof (push h W ctx _ M) as PM;unfold raise in PM;rewrite models_ren in PM;
 let PI:=fresh "pprior" in pose proof (push h W ctx _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_ren in PI;
 let PH:=fresh "psource" in pose proof (push h W ctx _ H) as PH;unfold raise in PH;rewrite source_ren in PH;
 unfold branch,raise;rewrite replaced_rename;
 let args:=constr:([Var 0;Var 1;Var 2;shape;outp]) in
 let seen:=constr:([Succ Zero;n;E;t;v]) in let EN:=fresh "en" in let EE:=fresh "ee" in let EV:=fresh "ev" in
 ArithmeticWorkerBodyZeroProjection.argument_at cl Replace args seen 0 ER;
 ArithmeticWorkerBodyZeroProjection.argument_at cl Replace args seen 1 EN;
 ArithmeticWorkerBodyZeroProjection.argument_at cl Replace args seen 2 EE;
 ArithmeticWorkerBodyZeroProjection.argument_at cl Replace args seen 3 ET;
 ArithmeticWorkerBodyZeroProjection.argument_at cl Replace args seen 4 EV;
 match goal with |-derives (?F::?C) _=>pose proof (under C F _ PM) as MM;pose proof (under C F _ PI) as II;
 pose proof (ArithmeticFusedRankOneReplayCases.aligned _ (up_parameters h S) (up h m) (up h t) (up h d) (up h n) (up h k) (up h E) (up h v)
 shape (Var 1) (Var 2) outp (under C F _ PH) ET EN EE EV) as HH end;
 eapply (ArithmeticFactTransport.transport _ _ _ _ [Succ Zero;Var 1;Var 2;shape;outp]);
 [split;[apply eq_reflexivity|split;[exact EN|split;[exact EE|split;[exact ET|split;[exact EV|exact tt]]]]]|].
Local Ltac earlier I ET edge:=eapply prior;[exact I|eapply right_equality;[exact ET|apply edge]].
Definition point_step G S N m T t d n k E v (M:derives G (models S N m T))
 (I:derives G (ArithmeticInductionSyntax.before (property S N m) t)) (H:derives G (source S m t d n k E v)):derives G (replaced N (Succ Zero) n E t v).
Proof.
 pose proof (and_left _ _ _ M) as P. assert (MS:derives G (conditions S)) by (get P).
 eapply (ArithmeticHereditaryFacts.cases _ Replace (worker_bound S) (syntax_table S) (Succ (syntax_bound S)) (worker_table S) (Succ (worker_bound S)) [Succ Zero;n;E;t;v]);[|exact (worker_model _ _ MS)|get H].
 split;[|].
 { enter_rule G S N m T t d n k E v M I H 4 replace_sort (unary TSort (Var 3)) (unary TSort (Var 3)) MM II HH ER ET.
   ArithmeticWorkerBodyZeroProjection.external_at replace_sort 0 Scope [Var 1;unary TSort (Var 3)] ST.
   eapply ArithmeticFusedRankOneReplayCases.sort;[exact MM|exact HH|exact ST]. }
 split;[|].
 { enter_rule G S N m T t d n k E v M I H 6 replace_variable (unary TVar (Var 3)) (Var 5) MM II HH ER ET.
   ArithmeticWorkerBodyZeroProjection.recursive_at replace_variable 0 EnvGet [Var 2;Var 4;Var 5] GT.
   ArithmeticWorkerBodyZeroProjection.external_at replace_variable 0 Natural [Var 3;Var 4] NG.
   eapply ArithmeticFusedRankOneReplayCases.variable;[exact MM|exact HH|exact GT|exact NG]. }
 Local Ltac binder ctx S N m T t d n k E v M I H lam tg:=
 let cl:=constr:(replace_binder tg) in let MM:=fresh "models" in let II:=fresh "prior" in let HH:=fresh "src" in let ER:=fresh "er" in let ET:=fresh "et" in
 let RA:=fresh "da" in let RB:=fresh "db" in let SH:=fresh "ds" in
 enter_rule ctx S N m T t d n k E v M I H 8 cl (binary tg (Var 3) (Var 4)) (binary tg (Var 5) (Var 6)) MM II HH ER ET;
 ArithmeticWorkerBodyZeroProjection.recursive_at cl 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] RA;
 ArithmeticWorkerBodyZeroProjection.recursive_at cl 1 EnvShift [Var 2;Var 7] SH;
 ArithmeticWorkerBodyZeroProjection.recursive_at cl 2 Replace [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] RB;
 eapply (ArithmeticFusedRankOneReplayCases.binder _ lam (up_parameters 8 S) (up_parameters 8 N) _ _ _ _ _ _ _ _ _ _ (Var 7));[exact MM|exact HH|
 earlier II ET ArithmeticBinaryConstructors.first_bound|earlier II ET ArithmeticBinaryConstructors.second_bound|
 eapply fixed;[exact ER|exact RA]|exact SH|eapply fixed;[exact ER|exact RB]].
 split;[binder G S N m T t d n k E v M I H false TPi|].
 split;[binder G S N m T t d n k E v M I H true TLam|].
 split;[|exact tt].
 enter_rule G S N m T t d n k E v M I H 8 replace_application (binary TApp (Var 3) (Var 4)) (Var 7) MM II HH ER ET.
 ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 0 Replace [Var 0;Var 1;Var 2;Var 3;Var 5] RA.
 ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 1 Replace [Var 0;Var 1;Var 2;Var 4;Var 6] RB.
 ArithmeticWorkerBodyZeroProjection.recursive_at replace_application 2 Apply [Var 0;Var 1;Var 5;Var 6;Var 7] AP.
 eapply (ArithmeticFusedRankOneReplayCases.application _ (up_parameters 8 S) (up_parameters 8 N) _ _ _ _ _ _ _ _ (Var 5) (Var 6));
 [exact MM|exact HH|earlier II ET ArithmeticBinaryConstructors.first_bound|earlier II ET ArithmeticBinaryConstructors.second_bound|
 eapply fixed;[exact ER|exact RA]|eapply fixed;[exact ER|exact RB]|].
 eapply ArithmeticFactTransport.transport;[|exact AP];split;[exact ER|repeat (split;[apply eq_reflexivity|]);exact tt].
Defined.
Definition row_step G S N m T t (M:derives G (models S N m T))
 (I:derives G (ArithmeticInductionSyntax.before (property S N m) t)):derives G (row S N m t).
Proof.
 pose proof (push 5 (box S m) G _ M) as PM;unfold raise in PM;rewrite models_ren in PM.
 pose proof (push 5 (box S m) G _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,property_ren in PI.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply point_step;[apply under;exact PM|apply under;exact PI|apply here].
Defined.
Definition with_table G S N m T t d n k E v (M:derives G (models S N m T)) (H:derives G (source S m t d n k E v)):derives G (replaced N (Succ Zero) n E t v).
Proof.
 assert (A:derives G (All (property S N m))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|].
   pose proof (renaming _ _ Datatypes.S M) as PM;rewrite models_ren in PM.
   apply all_intro,imp_intro;eapply row_step;[apply under;exact PM|rewrite <-past_property;apply here]. }
 pose proof (all_elim _ _ t A) as D;rewrite property_inst in D;exact (use_row _ _ _ _ _ _ _ _ _ _ D H).
Defined.
Definition replay G S N m t d n k E v (R:derives G (room S N m)) (H:derives G (source S m t d n k E v)):derives G (replaced N (Succ Zero) n E t v).
Proof.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite room_ren in PR.
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite source_ren in PH.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G (ArithmeticFusedRankOneEnvironmentReplay.seed (visible m)) (syntax_table N) (Succ (syntax_bound N))
 (Succ (ArithmeticFusedRankOneEnvironmentReplay.seed (visible m))))|];unfold shift_formula;rewrite replaced_rename.
 eapply (with_table _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term m) (Var 0) _ (shift_term d) _ (shift_term k));
 [apply and_intro;[apply under;exact PR|unfold ArithmeticFusedRankOneEnvironmentReplay.table,shift_term;rewrite <-visible_ren;eapply and_right;apply here]|apply under;exact PH].
Defined.
Definition recover G S N m n k E t v (R:derives G (room S N m))
 (BN:derives G (Le n m)) (BK:derives G (Le k m)) (BE:derives G (Le E m)) (BT:derives G (Le t m))
 (ES:derives G (scoped S n k E)) (NE:derives G (ArithmeticHereditaryNormalSyntax.environment S n E))
 (ST:derives G (ArithmeticCheckerFacts.fact (syntax_table S) (Succ (syntax_bound S)) Scope [k;t]))
 (V:derives G (replaced S (Succ Zero) n E t v)):derives G (replaced N (Succ Zero) n E t v).
Proof.
 eapply (replay _ S N m t Zero n k E v);[exact R|]. apply and_intro;[eapply left_equality;[apply symmetry,arithmetic,addition_zero|exact BT]|].
 apply and_intro;[exact (ArithmeticFusedZeroBinderBudget.initial G m n k E BN BK BE)|apply and_intro;[exact ES|apply and_intro;[exact NE|apply and_intro;assumption]]].
Defined.
End ArithmeticFusedRankOneReentry.
Print Assumptions ArithmeticFusedRankOneReentry.with_table.
Print Assumptions ArithmeticFusedRankOneReentry.recover.
