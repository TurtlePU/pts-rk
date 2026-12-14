(** Inversion of an optional pass from a literal binder. Reflexive children
    may be inspected even in a finite table too small to store their queries. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning
 ArithmeticHereditaryInversion ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticParallelPassNormal ArithmeticParallelPassViewSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSuperdevelopment ArithmeticContextualBeta ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticLocalAssignments.
Module ArithmeticSuperdevelopmentBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation same:=ArithmeticContextualBeta.identity.
Definition observed V D n t u:=Or (Eq t u) (pass V D n t u).
Lemma observed_rename V D n t u f:rename_formula f (observed V D n t u)=observed (rename_term f V) (rename_term f D) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold observed;cbn [rename_formula];rewrite pass_rename;reflexivity. Qed.
Lemma observed_subst V D n t u f:subst_formula f (observed V D n t u)=observed (subst_term f V) (subst_term f D) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold observed;cbn [subst_formula];rewrite pass_subst;reflexivity. Qed.
Definition options (l:bool):=[same;binder_rule (binder_tag l)].
Definition plan l:ArithmeticRelativeArgumentPruning.plan Context 1 (binder_tag l) ArithmeticSuperdevelopment.rules (options l).
Proof. destruct l;unfold ArithmeticSuperdevelopment.rules,options;cbn [binder_tag];ArithmeticHereditaryInversion.build_plan. Defined.
Definition continue G l V D n a b u X:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall A B,
 derives K (Eq (rename_term f u) (binary (binder_tag l) A B))->
 derives K (observed (rename_term f V) (rename_term f D) (rename_term f n) (rename_term f a) A)->
 derives K (observed (rename_term f V) (rename_term f D) (Succ (rename_term f n)) (rename_term f b) B)->derives K (rename_formula f X).
Section Cases.
Variables (G:list formula) (l:bool) (V R m D n a b u:term) (X:formula).
Hypothesis go:continue G l V D n a b u X.
Definition on r:=branch r G V R m D (Succ V) (query n (binary (binder_tag l) a b) u) X.
Definition identity:on same.
Proof.
 unfold on,branch,raise;eapply (go _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 V G _) (up 2 a) (up 2 b));
 [|apply or_left,eq_reflexivity|apply or_left,eq_reflexivity].
 match goal with |-derives ?K _=>let get:=constr:(argument K same R m D (Succ V) Context [Var 0;Var 1;Var 1] [n;binary (binder_tag l) a b;u]) in
 pose proof (get 1 eq_refl (here _ _)) as src;pose proof (get 2 eq_refl (here _ _)) as dst end.
 cbn [nth] in src,dst;unfold up in src;rewrite binary_rename in src;eapply transitivity;[apply symmetry;exact dst|exact src].
Defined.
Definition components:on (binder_rule (binder_tag l)).
Proof.
 unfold on,branch,raise;pose (h:=binder_tag l);pose (r:=binder_rule h).
 match goal with |-derives ?K _=>let get:=constr:(argument K r R m D (Succ V) Context [Var 0;binary h (Var 1) (Var 2);binary h (Var 3) (Var 4)] [n;binary h a b;u]) in
 pose proof (get 0 eq_refl (here _ _)) as en;pose proof (get 1 eq_refl (here _ _)) as src;pose proof (get 2 eq_refl (here _ _)) as dst;
 let sub:=constr:(recursive_premise K r R m D (Succ V) (query n (binary h a b) u)) in
 pose proof (sub 0 Context [Var 0;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as F;
 pose proof (sub 1 Context [Succ (Var 0);Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as S0 end.
 cbn [nth] in src;unfold up in src;rewrite binary_rename in src.
 eapply (go _ (fun i=>local_count (body r)+i) (ArithmeticFusedZeroFrameWitnesses.raised (local_count (body r)) V G _) (Var 3) (Var 4));[apply symmetry;exact dst| |].
 - apply or_right;eapply ArithmeticFactTransport.transport;[|exact F];split;[exact en|split;[eapply binary_first;exact src|split;[apply eq_reflexivity|exact tt]]].
 - apply or_right;eapply ArithmeticFactTransport.transport;[|exact S0];split;[apply successor;exact en|split;[eapply binary_second;exact src|split;[apply eq_reflexivity|exact tt]]].
Defined.
End Cases.
Theorem actual G l V R m D n a b u X (M:derives G (super V R m D)) (E:derives G (pass V D n (binary (binder_tag l) a b) u)) (go:continue G l V D n a b u X):derives G X.
Proof.
 eapply (run (options l) G V R m D (Succ V) (query n (binary (binder_tag l) a b) u));[split;[apply identity,go|split;[apply components,go|exact tt]]|].
 eapply ArithmeticRelativeArgumentPruning.prune;[apply plan|reflexivity|].
 eapply member_instance;[exact M|eapply and_left;exact E|eapply and_right;exact E].
Qed.
End ArithmeticSuperdevelopmentBinder.
Print Assumptions ArithmeticSuperdevelopmentBinder.actual.
