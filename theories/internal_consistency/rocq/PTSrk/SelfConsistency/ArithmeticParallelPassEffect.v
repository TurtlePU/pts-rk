(** Two computed function and argument values determine the contraction or
    rigid application even when the original substitution facts are in
    different finite syntax tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedShiftLambda ArithmeticTypedEnvironment ArithmeticTypedEnvironmentSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticModelCarrier ArithmeticSubstitutionFunctionality ArithmeticOriginalModelExistence
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticParallelPassEffect.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Definition substitution G p q b U v w (M:derives G (frame p)) (N:derives G (frame q)) (L:derives G (contracted p b U v)) (R:derives G (contracted q b U w)):derives G (Eq v w).
Proof.
 pose proof (renaming _ _ S (and_left _ _ _ M)) as m;rewrite model_rename in m.
 pose proof (renaming _ _ S (and_left _ _ _ N)) as n;rewrite model_rename in n.
 pose proof (renaming _ _ S L) as l;rewrite contracted_rename in l.
 pose proof (renaming _ _ S R) as r;rewrite contracted_rename in r.
 pose (Z:=Add (p 2) (q 2));eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G Z (Succ Z))|].
 unfold shift_formula;cbn [rename_formula]. eapply (ArithmeticSubstitutionFunctionality.substitution_unique _ (shift_term Z) (Var 0) Zero (shift_term U) (shift_term b));
 [eapply and_right;apply here| |].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term (p 2)) (shift_term Z));[apply ArithmeticAdditionCancellation.extend_right|relax m|eapply and_right;apply here|relax l].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term (q 2)) (shift_term Z));[apply ArithmeticDigitBounds.extend_left|relax n|eapply and_right;apply here|relax r].
Defined.
Definition lambda_beta G p F U v (B:derives G (beta p F U v)):derives G (ArithmeticTypedEnvironmentSyntax.lambda F).
Proof.
 eapply eliminate;[|exact B];unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;eapply and_left;apply here|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.
Definition beta_against G p q a b F U v w (M:derives G (frame p)) (N:derives G (frame q))
 (EF:derives G (Eq F (binary TLam a b))) (L:derives G (contracted p b U v)) (R:derives G (beta q F U w)):derives G (Eq v w).
Proof.
 pose (Z:=radius q);pose proof (push 2 Z G _ M) as mm;unfold raise in mm;rewrite frame_rename in mm.
 pose proof (push 2 Z G _ N) as nn;unfold raise in nn;rewrite frame_rename in nn.
 pose proof (push 2 Z G _ EF) as ff;unfold raise in ff;cbn [rename_formula] in ff;rewrite binary_rename in ff.
 pose proof (push 2 Z G _ L) as ll;unfold raise in ll;rewrite contracted_rename in ll.
 eapply eliminate;[|exact R];unfold raise;cbn [rename_formula].
 eapply substitution;[apply under;exact mm|apply under;exact nn|apply under;exact ll|].
 eapply ArithmeticFactTransport.transport;[|eapply and_right;apply here];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|split;[apply eq_reflexivity|exact tt]]]].
 eapply binary_second; eapply transitivity;[apply symmetry;eapply and_left;apply here|apply under;exact ff].
Defined.
Definition beta_unique G p q F U v w (M:derives G (frame p)) (N:derives G (frame q)) (L:derives G (beta p F U v)) (R:derives G (beta q F U w)):derives G (Eq v w).
Proof.
 pose (Z:=radius p);pose proof (push 2 Z G _ M) as mm;unfold raise in mm;rewrite frame_rename in mm.
 pose proof (push 2 Z G _ N) as nn;unfold raise in nn;rewrite frame_rename in nn.
 pose proof (push 2 Z G _ R) as rr;unfold raise in rr;rewrite beta_rename in rr.
 eapply eliminate;[|exact L];unfold raise;cbn [rename_formula].
 eapply beta_against;[apply under;exact mm|apply under;exact nn|eapply and_left;apply here|eapply and_right;apply here|apply under;exact rr].
Defined.
Definition agree G p q F U v w (M:derives G (frame p)) (N:derives G (frame q)) (L:derives G (effect p F U v)) (R:derives G (effect q F U w)):derives G (Eq v w).
Proof.
 eapply or_elim;[exact L| |].
 - eapply or_elim;[apply under;exact R| |].
   + eapply transitivity;[eapply and_right;apply under,here|apply symmetry;eapply and_right;apply here].
   + apply false_elim;eapply imp_elim;[eapply and_left;apply under,here|eapply lambda_beta;apply here].
 - eapply or_elim;[apply under;exact R| |].
   + apply false_elim;eapply imp_elim;[eapply and_left;apply here|eapply lambda_beta;apply under,here].
   + eapply beta_unique;[relax M|relax N|apply under,here|apply here].
Defined.
Definition transport G p f x a y v (F:derives G (Eq f x)) (A:derives G (Eq a y)) (E:derives G (effect p f a v)):derives G (effect p x y v).
Proof.
 pose proof (eq_subst G f x (effect (ren S p) (Var 0) (shift_term a) (shift_term v))) as e.
 unfold inst in e;rewrite !effect_subst in e;cbn [subst_term replace_zero] in e;rewrite !instantiate_shift_term in e.
 pose proof (eq_subst G a y (effect (ren S p) (shift_term x) (Var 0) (shift_term v))) as h.
 unfold inst in h;rewrite !effect_subst in h;cbn [subst_term replace_zero] in h;rewrite !instantiate_shift_term in h.
 assert (ep:forall g u z, effect (sub (replace_zero g) (ren S p)) u z v=effect p u z v).
 { intros;unfold effect,beta,beta_body,contracted,sub,ren,radius;fold (shift_term (p 0)) (shift_term (p 1)) (shift_term (p 2)) (shift_term (p 4));rewrite !instantiate_shift_term;reflexivity. }
 rewrite !ep in e,h;exact (h A (e F E)).
Defined.
End ArithmeticParallelPassEffect.
Print Assumptions ArithmeticParallelPassEffect.agree.
