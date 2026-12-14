(** A new lambda head in a literal single substitution is the selected
    argument. Its target typing, with the argument's known classifier grade,
    supplies the strict degree of the newly exposed binder in that context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticTreeCodes ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticDigitSubstitution
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion
 ArithmeticConstructorInversion ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticFactTransport
 ArithmeticHornCases ArithmeticClauseArguments ArithmeticTypedShiftLambda ArithmeticTypedEnvironment ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticReadbackNodeCases ArithmeticFusedZeroHead
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticTypingInversion ArithmeticTypedVariable ArithmeticTypedProductGrades ArithmeticTypedLambdaBody ArithmeticNormalReadIdentity
 ArithmeticWorkerBodyParallelRoot ArithmeticTypedRankDescent ArithmeticClauseRenaming ArithmeticContextInsertionSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments.
Module ArithmeticWorkerBodyParallelResetGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation Pi:= (binary TPi).
Local Abbreviation Lam:= (binary TLam).
Local Abbreviation Ext:= (binary GExtend).
Local Abbreviation Sort:= (unary TSort).

Definition plan : ArithmeticArgumentPruning.plan Substitute 3 TLam (ArithmeticCheckerInversion.selected Substitute) [subst_selected;subst_binder TLam].
Proof. unfold ArithmeticCheckerInversion.selected;ArithmeticConstructorInversion.build_plan. Defined.
Theorem selected G W R i u f ann body (M:derives G (model W R (Succ W)))
 (S:derives G (fact R (Succ W) Substitute [i;u;f;Lam ann body])) (N:derives G (Not (lambda f))):
 derives G (Eq u (Lam ann body)).
Proof.
 pose proof (ArithmeticArgumentPruning.checker G Substitute 3 TLam _ plan W R (Succ W)
  [i;u;f;Lam ann body] (pair_term ann body) eq_refl M S) as cases.
 eapply ArithmeticHornCases.run;[|exact cases];split;[|split;[|exact tt]].
 - unfold ArithmeticHornCases.branch,raise;cbn [rename_formula].
   match goal with |-derives ?K _=>
   let xs:=constr:([Var 0;Var 1;unary TVar (Var 2);Var 1]) in
   let ys:=constr:([i;u;f;Lam ann body]) in
   pose proof (ArithmeticClauseArguments.argument K subst_selected R (Succ W) Substitute xs ys 1 eq_refl (here _ _)) as e;
   pose proof (ArithmeticClauseArguments.argument K subst_selected R (Succ W) Substitute xs ys 3 eq_refl (here _ _)) as v end.
   eapply transitivity;[apply symmetry;exact e|exact v].
 - pose proof (push 7 W G _ N) as pn;unfold raise,Not in pn;cbn [rename_formula] in pn;rewrite lambda_rename in pn.
   unfold ArithmeticHornCases.branch,raise;apply false_elim;eapply imp_elim;[apply under;exact pn|].
   eapply ArithmeticTypedShiftLambda.shape_equal;[|apply ArithmeticTypedEnvironment.lambda_intro].
   exact (ArithmeticClauseArguments.argument _ (subst_binder TLam) R (Succ W) Substitute
    [Var 0;Var 1;Lam (Var 2) (Var 3);Lam (Var 4) (Var 5)] [i;u;f;Lam ann body] 2 eq_refl (here _ _)).
Qed.

Definition fields P n D ann t A r C a j b k:=And (Eq A (Pi ann C))
 (And (typing P n D ann (Sort a)) (And (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;j])
 (And (typing P (Succ n) (Ext D ann) C (Sort b)) (And (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;k])
 (And (ArithmeticTypedProductGrades.bounds j k r) (And (typing P (Succ n) (Ext D ann) t C)
 (And (normal P (Succ n) C) (normal P (Succ n) t)))))))).
Definition exposed P n D ann t A r:=exists_block 5 (normal_bound P)
 (fields (up_parameters 5 P) (up 5 n) (up 5 D) (up 5 ann) (up 5 t) (up 5 A) (up 5 r)
 (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma fields_rename P n D ann t A r C a j b k g:rename_formula g (fields P n D ann t A r C a j b k)=
 fields (rename_parameters g P) (rename_term g n) (rename_term g D) (rename_term g ann) (rename_term g t)
 (rename_term g A) (rename_term g r) (rename_term g C) (rename_term g a) (rename_term g j) (rename_term g b) (rename_term g k).
Proof. unfold fields;cbn [rename_formula];rewrite !typing_rename,!normal_rename,!fact_rename,ArithmeticTypedProductGrades.bounds_rename,
 !binary_rename,!unary_rename;reflexivity. Qed.
Lemma fields_subst P n D ann t A r C a j b k g:subst_formula g (fields P n D ann t A r C a j b k)=
 fields (subst_parameters g P) (subst_term g n) (subst_term g D) (subst_term g ann) (subst_term g t)
 (subst_term g A) (subst_term g r) (subst_term g C) (subst_term g a) (subst_term g j) (subst_term g b) (subst_term g k).
Proof. unfold fields,ArithmeticTypedProductGrades.bounds;cbn [subst_formula];
 rewrite !typing_subst,!normal_subst,!fact_subst,!ArithmeticTypedVariable.unary_subst,!ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma exposed_rename P n D ann t A r g:rename_formula g (exposed P n D ann t A r)=
 exposed (rename_parameters g P) (rename_term g n) (rename_term g D) (rename_term g ann) (rename_term g t)
 (rename_term g A) (rename_term g r).
Proof. unfold exposed;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_rename,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition expose_intro G P n D ann t A r C a j b k
 (bound:forall i,i<5->derives G (Le (nth i [k;b;j;a;C] Zero) (normal_bound P)))
 (pkt:derives G (fields P n D ann t A r C a j b k)):derives G (exposed P n D ann t A r).
Proof.
 unfold exposed;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i=>nth i [k;b;j;a;C] Zero));[exact bound|].
 rewrite fields_subst,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact pkt.
Defined.

Definition assemble G P n D ann t A r C a j b k
 (M:derives G (conditions P)) (NF:derives G (normal P n (Lam ann t)))
 (TY:derives G (typing P n D (Lam ann t) A)) (CL:derives G (classified P r n D A))
 (EA:derives G (Eq A (Pi ann C))) (TA:derives G (typing P n D ann (Sort a)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;j]))
 (TB:derives G (typing P (Succ n) (Ext D ann) C (Sort b)))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;k])):
 derives G (fields P n D ann t A r C a j b k).
Proof.
 pose proof (ArithmeticFusedZeroHead.children G P LamNode n ann t M NF) as kids.
 assert (TP:derives G (typing P n D (Lam ann t) (Pi ann C))).
 { eapply ArithmeticFactTransport.transport;[|exact TY];repeat split;try apply eq_reflexivity;exact EA. }
 pose proof (eq_subst G A (Pi ann C) (classified (rename_parameters S P) (shift_term r) (shift_term n) (shift_term D) (Var 0))) as F.
 unfold inst in F;rewrite !classified_subst,!parameters_inst in F;cbn [subst_term replace_zero] in F;rewrite !instantiate_shift_term in F.
 pose proof (ArithmeticTypedRankDescent.classified_bounds G P r n D ann C a j b k M
  (and_left _ _ _ kids) TA TB NA NB (F EA CL)) as bound.
 pose proof (ArithmeticTypedLambdaBody.body G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) n D ann t ann C
  (normal_model G P M) (and_left _ _ _ kids) TP) as BT.
 pose proof (ArithmeticWorkerBodyParallelRoot.codomain G P n D ann t ann C M TP) as NC.
 unfold fields;repeat first [assumption|exact (and_right _ _ _ BT)|exact (and_right _ _ _ kids)|apply and_intro].
Defined.

Definition graded G P n D ann t A r (M:derives G (conditions P))
 (NF:derives G (normal P n (Lam ann t))) (TY:derives G (typing P n D (Lam ann t) A))
 (CL:derives G (classified P r n D A)):derives G (exposed P n D ann t A r).
Proof.
 pose (V:=normal_bound P);pose (R:=syntax_table P);pose (m:=Succ (syntax_bound P));pose (T:=normal_table P).
 pose proof (ArithmeticFusedZeroHead.children G P LamNode n ann t M NF) as kids.
 pose proof (and_left _ _ _ kids) as ann_normal; change (derives G (normal P n ann)) in ann_normal.
 pose proof (push 11 V G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 11 V G _ ann_normal) as nn;unfold raise in nn;rewrite normal_rename in nn.
 pose proof (push 11 V G _ NF) as nf;unfold raise in nf;rewrite normal_rename,binary_rename in nf.
 pose proof (push 11 V G _ TY) as ty;unfold raise in ty;rewrite typing_rename,binary_rename in ty.
 pose proof (push 11 V G _ CL) as cl;unfold raise in cl;rewrite classified_rename in cl.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TLam V R m T (Succ V) n D _ A (normal_model G P M) TY)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise;rewrite exposed_rename.
 match goal with |-derives ?K _=>
 let rule:=constr:(ArithmeticNormalizedProgram.typing_lambda) in
 let slot:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let xs:=constr:([Var 0;Var 1;Lam (Var 2) (Var 3);Pi (Var 4) (Var 5)]) in
 let ys:=constr:([n;D;Lam ann t;A]) in
 let call:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing ys) in
 let args:=constr:(ArithmeticRelativeHornArguments.argument K rule R m T (Succ V) slot xs ys) in
 let rcl:=constr:(ArithmeticRelativeHornArguments.recursive_premise K rule R m T (Succ V) call) in
 let ext:=constr:(ArithmeticRelativeHornArguments.external_premise K rule R m T (Succ V) call) in
 pose proof (args 0 eq_refl (here _ _)) as en;
 pose proof (args 1 eq_refl (here _ _)) as ed;
 pose proof (args 2 eq_refl (here _ _)) as subj;
 pose proof (args 3 eq_refl (here _ _)) as obj;
 pose proof (rcl 1 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as rd;
 pose proof (rcl 2 slot [Var 0;Var 1;Var 4;Sort (Var 7)] ltac:(cbn;lia) eq_refl (here _ _)) as sd;
 pose proof (rcl 3 slot [Succ (Var 0);Ext (Var 1) (Var 4);Var 5;Sort (Var 9)] ltac:(cbn;lia) eq_refl (here _ _)) as sc;
 pose proof (ext 0 Natural [Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)) as na;
 pose proof (ext 1 Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl (here _ _)) as nb end.
 cbn [nth] in subj,obj;unfold up in subj;rewrite binary_rename in subj.
 match goal with |-derives ?K _=>assert (ea:derives K (Eq (up 11 ann) (Var 4))) end.
 { eapply (ArithmeticNormalReadIdentity.readback_identity _ true);[eapply (normal_model _ (up_parameters 11 P));apply under;exact mm|apply under;exact nn|].
   eapply ArithmeticFactTransport.transport;[|exact rd].
   split;[exact en|split;[eapply binary_first;exact subj|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply expose_intro with (C:=Var 5) (a:=Var 7) (j:=Var 8) (b:=Var 9) (k:=Var 10).
 - intros [|[|[|[|[|z]]]]] hz;try lia;apply under;apply (ArithmeticClauseAssignments.variable_bound 11 V G);lia.
 - eapply assemble;[apply under;exact mm|apply under;exact nf|apply under;exact ty|apply under;exact cl| | |exact na| |exact nb].
   + eapply transitivity;[apply symmetry;exact obj|apply binary_equal;[apply symmetry;exact ea|apply eq_reflexivity]].
   + eapply ArithmeticFactTransport.transport;[|exact sd];split;[exact en|split;[exact ed|split;[apply symmetry;exact ea|split;[apply eq_reflexivity|exact tt]]]].
   + eapply ArithmeticFactTransport.transport;[|exact sc];split;[apply successor;exact en|split;[apply binary_equal;[exact ed|apply symmetry;exact ea]|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Theorem fresh G W R P i u f ann t n D A a av r
 (MR:derives G (model W R (Succ W))) (MP:derives G (conditions P))
 (S:derives G (fact R (Succ W) Substitute [i;u;f;Lam ann t])) (NL:derives G (Not (lambda f)))
 (NU:derives G (normal P n u)) (TU:derives G (typing P n D u A))
 (TA:derives G (typing P n D A (Sort a))) (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (L:derives G (Le av r)):derives G (exposed P n D ann t A r).
Proof.
 pose proof (selected G W R i u f ann t MR S NL) as E.
 eapply graded;[exact MP| | |exact (ArithmeticTypedEnvironment.class_intro G P r n D A a av NA L TA)].
 - eapply ArithmeticFactTransport.transport;[|exact NU];split;[apply eq_reflexivity|split;[exact E|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|exact TU];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|exact tt]]]].
Qed.
End ArithmeticWorkerBodyParallelResetGrade.
Print Assumptions ArithmeticWorkerBodyParallelResetGrade.selected.
Print Assumptions ArithmeticWorkerBodyParallelResetGrade.graded.
Print Assumptions ArithmeticWorkerBodyParallelResetGrade.fresh.
