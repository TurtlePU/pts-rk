(** The lambda and application cases consume their actual original child substitutions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTreeDeductions ArithmeticRelativeHornCases ArithmeticFactTransport.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
From ObserverSubstitution Require Import VariableWitness ShiftResources.
From ObserverSubstitution Require Import ForwardBank CutInduction.
From ObserverContraction Require Import Canonical.
From ObserverForwardCost Require Import CostLinks Bank Induction JoinMeasured Fields LeafCosts.
From ObserverExpansion Require Traversal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Ltac open_children G P flag M O:=
 pose proof (Traversal.invert G flag _ _ _ _ _ _ _ _ _ _ ltac:(component M) O) as children0;
 unfold Traversal.children in children0;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact children0];
 unfold ArithmeticQuantifierBlocks.raise;output;
 match goal with |-derives (?mat::?ctx) _=>pose (mv:=enter G 3 (old_bound P) mat);pose proof (here ctx mat) as data0 end.
Lemma lambda G P k a E F u w A b x y q d (M:derives G (ready P)) (I:derives G (prior P d))
 (C:derives G (rawf P Substitute [k;u;lam A b;lam x y])) (Shift0:derives G (rawf P Shift [Zero;u;w]))
 (B:derives G (rawf P Substitute [Succ k;w;b;y])) (Alg:derives G (aligned P k a E F u))
 (O:derives G (old P Tree [a;E;lam A b;q;d])):
 derives G (rebuilt P true a F (lam x y) q d).
Proof.
 pose proof (reserve _ _ true _ _ _ _ _ _ _ _ _ M O C Alg) as pay. pose proof (and_left _ _ _ M) as models0.
 open_children G P true models0 O;carry mv models0;carry mv M;carry mv I;carry mv pay;carry mv Alg;carry mv B;carry mv Shift0.
 pose (eq_q:=and_left _ _ _ data0). pose (rest:=and_right _ _ _ data0). pose (eq_d:=and_left _ _ _ rest).
 pose (body:=and_right _ _ _ (and_right _ _ _ rest)). pose (lt:=and_left _ _ _ (and_right _ _ _ rest)).
 eapply rebuilt_q;[exact eq_q|eapply rebuilt_d;[exact eq_d|]].
 apply JoinMeasured.lambda;[exact M|eapply price_for_q;[apply symmetry;exact eq_q|eapply price_for_d;[apply symmetry;exact eq_d|exact pay]]|].
 eapply child;[exact models0|exact I|exact lt|exact body|exact B|].
 eapply after_binder;[exact M|exact Alg|exact body|exact Shift0].
Qed.
Lemma application G P k a E F u l r x y q d (M:derives G (ready P)) (I:derives G (prior P d))
 (C:derives G (rawf P Substitute [k;u;app l r;app x y]))
 (L:derives G (rawf P Substitute [k;u;l;x])) (B:derives G (rawf P Substitute [k;u;r;y]))
 (Alg:derives G (aligned P k a E F u)) (O:derives G (old P Tree [a;E;app l r;q;d])):
 derives G (rebuilt P true a F (app x y) q d).
Proof.
 pose proof (reserve _ _ true _ _ _ _ _ _ _ _ _ M O C Alg) as pay. pose proof (and_left _ _ _ M) as models0.
 open_children G P false models0 O;carry mv models0;carry mv M;carry mv I;carry mv pay;carry mv Alg;carry mv B;carry mv L.
 pose (eq_d:=and_left _ _ _ data0). pose (one:=and_right _ _ _ data0). pose (two:=and_right _ _ _ one).
 pose (kids:=and_right _ _ _ two). pose (dom:=and_left _ _ _ kids). pose (fn:=and_left _ _ _ (and_right _ _ _ kids)).
 pose (arg:=and_right _ _ _ (and_right _ _ _ kids)).
 pose proof (ShiftResources.copy _ _ _ _ models0 dom) as dom0.
 eapply rebuilt_d;[exact eq_d|eapply JoinMeasured.application;[exact M|apply price_for_d with (d:=ArithmeticClauseFormula.up 3 d);[apply symmetry;exact eq_d|exact pay]|exact dom0| |]].
 - eapply child;[exact models0|exact I|exact (and_left _ _ _ one)|exact fn|exact L|exact Alg].
 - eapply child;[exact models0|exact I|exact (and_left _ _ _ two)|exact arg|exact B|exact Alg].
Qed.
Lemma no_product G P a E A b q d (M:derives G (models P)) (O:derives G (old P Tree [a;E;binary TPi A b;q;d])):
 derives G Bot.
Proof. eapply ObservationProgram.inversion;[component M|exact O|]. cbn [heads branches];repeat split;unfold branch.
all:eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate. Qed.
Print Assumptions lambda.
Print Assumptions application.
