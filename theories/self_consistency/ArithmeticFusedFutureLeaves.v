(** Close the sort and variable rows in every bounded frame. The original
    typing supplies the numeral, lookup, index and actual sort classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTreeDeductions
 ArithmeticTypingLeafSteps ArithmeticTypingLeafValues ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedWorkerLeaves ArithmeticFusedWorkerRow ArithmeticFusedTypingInvariant ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureSupportedPrior ArithmeticFusedFutureFrameInduction.
Module ArithmeticFusedFutureLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation tag:=ArithmeticTypingLeafSteps.tag.
Local Abbreviation uv b a:=(unary (tag b) a).
Local Abbreviation zero_sort:=(unary TSort (nc 0)).
Local Abbreviation natf P a i:=(ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]).
Local Abbreviation wk:=ArithmeticFusedWorkerRow.point.
Local Abbreviation setup:=ArithmeticFusedWorkerLeaves.setup.
Definition data (v:bool) P k C A i:=if v then And (lookup P C i A) (Le (Succ i) k) else Eq zero_sort A.
Definition read G (v:bool) P k C a A X (M:derives G (conditions P)) (T0:derives G (typing P k C (uv v a) A))
 (cb:forall K f,mv G K f->forall i,derives K (natf (rename_parameters f P) (rn f a) i)->derives K (data v (rename_parameters f P) (rn f k) (rn f C) (rn f A) i)->derives K (rename_formula f X)):derives G X.
Proof. pose (V:=normal_bound P);pose (R:=syntax_table P);pose (d:=Succ (syntax_bound P));pose (T:=normal_table P).
 destruct v;
 [eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TVar V R d T (Succ V) k C a A (normal_model G P M) T0)]|
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TSort V R d T (Succ V) k C a A (normal_model G P M) T0)]];
 split;try exact tt;unfold ArithmeticRelativeHornCases.branch,raise.
 - eapply (cb _ (fun i=>5+i) (ArithmeticFusedZeroFrameWitnesses.raised 5 V G _) (Var 3)).
   all:match goal with |-derives ?K _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_variable) in let op:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
   let xs:=constr:([k;C;unary TVar a;A]) in let arg:=constr:(ArithmeticRelativeHornArguments.argument K rule R d T (Succ V) op [Var 0;Var 1;unary TVar (Var 2);Var 4] xs) in
   let q:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs) in
   pose proof (arg 0 eq_refl (here _ _)) as ek;pose proof (arg 1 eq_refl (here _ _)) as ec;pose proof (arg 2 eq_refl (here _ _)) as ea;pose proof (arg 3 eq_refl (here _ _)) as et;
   pose proof (ArithmeticRelativeHornArguments.external_premise K rule R d T (Succ V) q 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as nf;
   pose proof (ArithmeticRelativeHornArguments.external_premise K rule R d T (Succ V) q 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as lk;
   pose proof (ArithmeticRelativeHornArguments.tests K rule R d T (Succ V) q (here _ _)) as test end.
   + cbn [nth] in ea;unfold up in ea;rewrite ArithmeticArgumentPruning.unary_rename in ea.
     eapply ArithmeticFactTransport.transport;[|exact nf];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ea|split;[apply eq_reflexivity|exact tt]].
   + apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact lk];split;[exact ec|split;[apply eq_reflexivity|split;[exact et|exact tt]]]|eapply right_equality;[exact ek|eapply and_left;exact test]].
 - eapply (cb _ (fun i=>4+i) (ArithmeticFusedZeroFrameWitnesses.raised 4 V G _) (Var 3)).
   + match goal with |-derives ?K _=>let rule:=constr:(ArithmeticNormalizedProgram.typing_sort) in let op:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
     let xs:=constr:([k;C;unary TSort a;A]) in let q:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing xs) in
     pose proof (ArithmeticRelativeHornArguments.argument K rule R d T (Succ V) op [Var 0;Var 1;unary TSort (Var 2);zero_sort] xs 2 eq_refl (here _ _)) as ea;
     pose proof (ArithmeticRelativeHornArguments.external_premise K rule R d T (Succ V) q 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as nf end.
     cbn [nth] in ea;unfold up in ea;rewrite ArithmeticArgumentPruning.unary_rename in ea.
     eapply ArithmeticFactTransport.transport;[|exact nf];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ea|split;[apply eq_reflexivity|exact tt]].
   + exact (ArithmeticFusedZeroFrameWitnesses.raised 4 V G _ _ (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model G P M) T0)).
Defined.
Definition change_type G P N I B r k C n D E t A T L (EQ:derives G (Eq A T)) (H:derives G (wk P N I B r k C n D E t A L)):
 derives G (wk P N I B r k C n D E t T L).
Proof. pose proof (eq_subst G A T (wk (rename_parameters S P) (rename_parameters S N) (shift_term I) (shift_term B) (shift_term r) (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E) (shift_term t) (Var 0) (shift_term L)) EQ) as Q.
 unfold inst in Q;rewrite !ArithmeticFusedWorkerRow.point_subst,!parameters_inst,!instantiate_shift_term in Q;exact (Q H).
Defined.
Definition point G v P N I B r k C n D E a A L (M:derives G (setup P N I B)):derives G (wk P N I B r k C n D E (uv v a) A L).
Proof. do 3 apply imp_intro.
 match goal with |-derives ?K ?X=>assert (H:derives K (setup P N I B)) by (do 3 apply under;exact M);
 assert (V:derives K (wk P N I B r k C n D E (uv v a) A L)) end.
 { eapply (read _ v P k C a A);[eapply and_left;exact H|apply here|]. intros J f m i NI DT;rewrite ArithmeticFusedWorkerRow.point_rename,ArithmeticArgumentPruning.unary_rename.
   pose proof (m _ H) as HM;rewrite ArithmeticFusedTypingInvariant.setup_rename in HM;destruct v.
   - eapply (ArithmeticFusedWorkerLeaves.variable _ _ _ _ _ _ _ _ _ _ _ _ i);[exact HM|exact NI|eapply and_left;exact DT|eapply and_right;exact DT].
   - eapply (change_type _ _ _ _ _ _ _ _ _ _ _ _ zero_sort);[exact DT|eapply (ArithmeticFusedWorkerLeaves.sort _ _ _ _ _ _ _ _ _ _ _ _ i);assumption]. }
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ V (under _ _ _ (under _ _ _ (here _ _)))) (under _ _ _ (here _ _))) (here _ _)).
Defined.
Module F:=ArithmeticFusedFutureWorldEnvironment.ArithmeticFusedFutureWorldEnvironment.
Module R:=ArithmeticFusedFutureSupportedPrior.ArithmeticFusedFutureSupportedPrior.
Module L:=ArithmeticFusedFutureFrameInduction.ArithmeticFusedFutureFrameInduction.
Definition row G v P I B a (M:derives G (setup (F.source P) (F.target P) I B)):derives G (R.row P I B (uv v a)).
Proof. apply imp_intro,imp_intro,and_intro.
 - pose proof (push 2 (R.box P I) _ _ (under _ (F.entries P) _ (under _ (R.contextual P) _ M))) as PM;unfold raise in PM;rewrite ArithmeticFusedTypingInvariant.setup_rename in PM.
   apply introduce;unfold R.base,up;rewrite ArithmeticArgumentPruning.unary_rename;eapply point;exact PM.
 - pose proof (push 4 (R.box P I) _ _ (under _ (F.entries P) _ (under _ (R.contextual P) _ M))) as PM;unfold raise in PM;rewrite ArithmeticFusedTypingInvariant.setup_rename in PM.
   apply introduce,imp_intro,imp_intro;unfold up;rewrite ArithmeticArgumentPruning.unary_rename;eapply point;apply under,under;exact PM.
Defined.
Theorem all_frames G v P Z I B a (M:derives G (setup (F.source P) (F.target P) I B)):derives G (L.rows P Z I B (uv v a)).
Proof. pose proof (push 5 Z G _ M) as PM;unfold raise in PM;rewrite ArithmeticFusedTypingInvariant.setup_rename in PM.
 apply introduce;unfold up;rewrite ArithmeticArgumentPruning.unary_rename;eapply row;exact PM. Qed.
End ArithmeticFusedFutureLeaves.
Print Assumptions ArithmeticFusedFutureLeaves.all_frames.
