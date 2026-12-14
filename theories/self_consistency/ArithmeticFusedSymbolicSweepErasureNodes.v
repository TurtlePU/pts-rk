(** Compare the raw effects of a decorated and an ordinary sweep once their
    two child results agree. The beta case compares the actual substitutions
    in the two independently allocated syntax tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedEnvironment ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyParallelProgram
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticLiftedPassAgreementEffects
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNormal ArithmeticParallelPassEffect
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicSweepErasureSyntax.
Module ArithmeticFusedSymbolicSweepErasureNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedPassProgram.ArithmeticLiftedPassProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedSymbolicSweepErasureSyntax.ArithmeticFusedSymbolicSweepErasureSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation eff:=ArithmeticParallelPassViewSyntax.effect. Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Abbreviation data:=ArithmeticLiftedPassCases.observations.
Definition neutral G q h a b U v (E:derives G (eff q (rigid h a b) U v)):derives G (Eq (app (rigid h a b) U) v).
Proof. eapply or_elim;[exact E|apply symmetry;eapply and_right;apply here|].
 apply false_elim;eapply imp_elim;[apply ArithmeticParallelPassNormal.rigid_neutral|eapply ArithmeticParallelPassEffect.lambda_beta;apply here].
Defined.
Definition contract G q W R a b U x v (mr:derives G (ArithmeticCheckerFacts.model W R (Succ W)))(mq:derives G (frame q))
 (raw:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;U;b;x]))(E:derives G (eff q (lam a b) U v)):derives G (Eq x v).
Proof.
 eapply or_elim;[exact E|apply false_elim;eapply imp_elim;[eapply and_left;apply here|apply ArithmeticTypedEnvironment.lambda_intro]|].
 pose (z:=ArithmeticParallelPassViewSyntax.radius q).
 match goal with |- derives ?K _=>pose (lift:=fun F (h:derives G F)=>push 2 z K _ (under _ _ _ h)) end.
 pose proof (lift _ mr) as mm;unfold raise in mm;rewrite model_rename in mm.
 pose proof (lift _ (and_left _ _ _ mq)) as qq;unfold raise in qq;rewrite model_rename in qq.
 pose proof (lift _ raw) as rr;unfold raise in rr;rewrite fact_rename in rr.
 eapply eliminate;[|apply here];unfold raise;cbn [rename_formula].
 eapply (ArithmeticLiftedPassAgreementEffects.raw _ (up 2 W)(up 2 R)(up 2 (q 2))(up 2 (q 1))(up 2 U)(up 2 b));[apply under;exact mm|apply under;exact qq|apply under;exact rr|].
 eapply ArithmeticFactTransport.transport;[|eapply and_right;apply here];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|split;[apply eq_reflexivity|exact tt]]]].
 match goal with |-derives (?F::?J) _=>pose proof (and_left _ _ _ (here J F)) as shape end.
 unfold ArithmeticParallelPassViewSyntax.beta_body in shape;unfold up in shape;rewrite binary_rename in shape.
 apply symmetry;eapply binary_second;exact shape.
Defined.
Definition node k:=match k with Binder true=>LamNode|Binder false=>PiNode|_=>AppNode end.
Definition binary_kind k:=match k with Leaf _=>False|_=>True end.
Definition at_children G p q (s:fs) k v x y (nk:binary_kind k)
 (mr:derives G (ArithmeticCheckerFacts.model (p 3)(p 2)(Succ(p 3))))(mq:derives G (frame q))
 (ih:derives G (prior p q (source k s)))(rows:derives G (data p k s))
 (d:derives G (details q (node k)(s 0)(s 1)(s 2)v x y)):derives G (Eq (dest k s) v).
Proof.
 destruct k as [h|h|h|];[destruct nk| | |].
 all: pose (left:=and_left _ _ _ rows);pose (right:=and_right _ _ _ rows);
      pose (u:=and_left _ _ _ d);pose (r:=and_left _ _ _ (and_right _ _ _ d));pose (out:=and_right _ _ _ (and_right _ _ _ d)).
 - pose (lx:=child G p q (source (Binder h) s) (s 0)(s 1)(s 3)(s 7)(s 9) x ih
     (first_bound G (ArithmeticWorkerBodyParallelProgram.binder_tag h) _ _) left u).
   assert (o:derives G (ArithmeticParallelPassObservation.obs q (Succ (s 0))(s 2)y)) by (destruct h;exact r).
   pose (ry:=child G p q (source (Binder h) s) (Succ(s 0))(s 2)(s 4)(s 8)(s 10) y ih
     (second_bound G (ArithmeticWorkerBodyParallelProgram.binder_tag h) _ _) right o).
   eapply (transitivity G _ (binary (ArithmeticWorkerBodyParallelProgram.binder_tag h) x y));[apply binary_equal;assumption|].
   apply symmetry;destruct h;exact out.
 - pose (lx:=child G p q (source (Keep h) s) (s 0)(s 1)(s 3)(rigid h (s 7)(s 11))(s 9) x ih (first_bound G TApp _ _) left u).
   pose (ry:=child G p q (source (Keep h) s) (s 0)(s 2)(s 4)(s 8)(s 10) y ih (second_bound G TApp _ _) right r).
   eapply neutral;eapply ArithmeticParallelPassEffect.transport;[apply symmetry;exact lx|apply symmetry;exact ry|exact out].
 - pose (lx:=child G p q (source Beta s)(s 0)(s 1)(s 3)(lam (s 7)(s 11))(function_label Beta s) x ih (first_bound G TApp _ _) left u).
   pose (ry:=child G p q (source Beta s)(s 0)(s 2)(s 4)(s 8)(s 10) y ih (second_bound G TApp _ _) (and_left _ _ _ right) r).
   eapply (contract G q (p 3)(p 2)(s 7)(s 11)(s 8));[exact mr|exact mq|do 2 eapply and_right;exact right|].
   eapply ArithmeticParallelPassEffect.transport;[apply symmetry;exact lx|apply symmetry;exact ry|exact out].
Qed.
End ArithmeticFusedSymbolicSweepErasureNodes.
Print Assumptions ArithmeticFusedSymbolicSweepErasureNodes.at_children.
