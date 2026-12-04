(** Compare the grades assigned to equal, independently typed classifier
    outputs. The comparison observer is built internally above both inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum.
Module ArithmeticGreedyClassifierGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition footprint P:=Add (syntax_bound P) (normal_bound P).
Definition inclusion G P w R N T H (M:derives G (conditions P)) (Q:derives G (conditions (ArithmeticTypedModelSyntax.instance w R N T H))) (B:derives G (Le (footprint P) w)):derives G (ArithmeticTypedSourceTransfer.includes P (ArithmeticTypedModelSyntax.instance w R N T H)).
Proof. apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact M|apply and_intro;[eapply ArithmeticTypedSourceTransfer.joint;exact Q|]]. apply and_intro;eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]|apply ArithmeticTypedModelSyntax.syntax_cover|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]|apply ArithmeticTypedModelSyntax.normal_cover]. Defined.
Definition lift_sort G P Q n D t a i (I:derives G (ArithmeticTypedSourceTransfer.includes P Q)) (H:derives G (sorted P n D t a i)):derives G (sorted Q n D t a i).
Proof. apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary G P Q ArithmeticNormalizedProgram.Typing [n;D;t;unary TSort a]);[exact I|eapply and_left;exact H]|eapply (ArithmeticTypedSourceTransfer.numeric G P Q Natural [a;i]);[exact I|eapply and_right;exact H]]. Defined.
Definition agree G P Q n D t u a b i j (M:derives G (conditions P)) (N:derives G (conditions Q)) (E:derives G (Eq t u)) (A:derives G (sorted P n D t a i)) (B:derives G (sorted Q n D u b j)):derives G (Eq i j).
Proof.
 pose (w:=Add (footprint P) (footprint Q));apply (ArithmeticSourceModelWitnesses.with_model G w);intros K f R Z T H m _ _ _ _ big.
 pose proof (m _ M) as mm;rewrite conditions_rename in mm;pose proof (m _ N) as nn;rewrite conditions_rename in nn;pose proof (m _ A) as aa;rewrite sorted_rename in aa;pose proof (m _ B) as bb;rewrite sorted_rename in bb.
 pose proof (inclusion K (rename_parameters f P) (rename_term f w) R Z T H mm big (ArithmeticAdditionCancellation.extend_right K _ _)) as incL.
 pose proof (inclusion K (rename_parameters f Q) (rename_term f w) R Z T H nn big (ArithmeticDigitBounds.extend_left K _ _)) as incR.
 pose proof (lift_sort _ _ _ _ _ _ _ _ incL aa) as L;pose proof (lift_sort _ _ _ _ _ _ _ _ incR bb) as V;cbn [rename_formula].
 eapply (sorted_unique K _ _ _ (rename_term f t));[exact big|exact L|]. apply and_intro;[|eapply and_right;exact V]. eapply ArithmeticFactTransport.transport;[|eapply and_left;exact V];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact (m _ E)|split;[apply eq_reflexivity|exact tt]]]].
Qed.
Definition with_normal G P n t X (M:derives G (conditions P)) (N:derives G (normal P n t)) (use:forall K f q,ext G K f->derives K (frame q)->derives K (fixed q (rename_term f n) (rename_term f t))->derives K (rename_formula f X)):derives G X.
Proof.
 pose proof (renaming _ _ S M) as mm;rewrite conditions_rename in mm;pose proof (renaming _ _ S N) as nn;rewrite normal_rename in nn.
 eapply ex_elim;[exact (ArithmeticWorkerBodyParallelProgram.exists_model G Zero (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)))|].
 eapply (use _ S (ArithmeticTypedSourceParallelContractum.source (rename_parameters S P) (Var 0)));[apply ArithmeticSourceModelWitnesses.under_binder|unfold frame;apply and_intro;[eapply original_model;apply under;exact mm|apply and_intro;[eapply normal_model;apply under;exact mm|eapply and_right;apply here]]|apply or_left,under;exact nn].
Defined.
End ArithmeticGreedyClassifierGrades.
Print Assumptions ArithmeticGreedyClassifierGrades.agree.
