(** Recover both graded child outputs from a substitution into an application,
    product or abstraction and the literal raw shape of its result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticSubstitutionNodeView ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionChildren
 ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionSyntax ArithmeticStampCopyStorage ArithmeticStampCopySubstitution
 ArithmeticStampCopyResult ArithmeticStampCopyNodes ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStructuralCopyChildren.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation tables:=ArithmeticStampCopyStorage.tables.
Local Abbreviation out:=ArithmeticStampCopyResult.output.
Local Abbreviation frame:=ArithmeticRankedSubstitutionRequest.node.
Local Abbreviation base:=ArithmeticRankedSubstitutionFrame.setup.
Local Abbreviation replace:=ArithmeticRankedSubstitutionSyntax.replaced.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Definition outputs p kind s k m A B:=And (ArithmeticStampCopyNodes.cop_left p kind s k m A)(ArithmeticStampCopyNodes.cop_right p kind s k m B).
Lemma outputs_ren p kind s k m A B f:rename_formula f (outputs p kind s k m A B)=outputs (ren f p) kind (ren f s)(rn f k)(rn f m)(rn f A)(rn f B).
Proof. unfold outputs,ArithmeticStampCopyNodes.cop_left;cbn [rename_formula];rewrite ArithmeticStampCopyResult.output_rename,ArithmeticStampCopyNodes.right_ren,ArithmeticRankedSubstitutionChildren.flag1_rename;reflexivity. Qed.
Theorem both G p b v s k j m x A B (M:derives G (model_at p))(C:tables G p)
 (S:rq G p (shape b v) s k j m x (binary (tag(node(shape b v))) A B)):derives G (outputs p (shape b v) s k m A B).
Proof.
 pose (kind:=shape b v);pose (q:=node kind);pose (T:=base (frame S)).
 assert (raw:derives G (replace p k x (binary (tag q)(s 2)(s 3))(binary (tag q) A B))) by (unfold q,kind;destruct b,v;exact (ArithmeticRankedSubstitutionRequest.substitution S)).
 pose proof (ArithmeticSubstitutionNodeView.node_view G q (p 13)(p 14) k x (s 2)(s 3)(binary (tag q) A B)(ArithmeticRankedSubstitutionFrame.operation_model T) raw) as shape0.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact shape0];unfold ArithmeticQuantifierBlocks.raise;rewrite outputs_ren.
 match goal with |-derives (?H::?D) _=>pose (f:=fun i=>3+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 3 G (p 13) H);pose (J:=H::D);pose proof (here D H) as row end.
 pose (p0:=ren f p);pose (ss:=ren f s);pose proof (ArithmeticRankedSubstitutionRequest.lift G p kind s k j m x (binary (tag q) A B) J f mv S) as req;rewrite binary_rename in req.
 pose proof (and_left J _ _ row) as eq;change (derives J (Eq (rn f (binary (tag q) A B))(binary (tag q)(Var 2)(Var 1)))) in eq;rewrite binary_rename in eq;pose proof (symmetry _ _ _ (binary_first _ (tag q) _ _ _ _ eq)) as ea;pose proof (symmetry _ _ _ (binary_second _ (tag q) _ _ _ _ eq)) as eb.
 assert (L:derives J (replace p0 (rn f k)(rn f x)(ss 2)(rn f A))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact row];repeat first [split|exact tt|apply eq_reflexivity|exact ea]. }
 assert (R:derives J (replace p0 (next q (rn f k))(Var 0)(ss 3)(rn f B))).
 { eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact row];repeat first [split|exact tt|apply eq_reflexivity|exact eb]. }
 pose proof (ArithmeticRankedSubstitutionChildren.child_inputs J p0 b v ss (rn f k)(rn f j)(rn f m)(rn f x)(binary (tag q)(rn f A)(rn f B))(rn f A)(rn f B)(Var 0) req (eq_reflexivity _ _) (and_left _ _ _ (and_right _ _ _ row)) L R) as ii.
 pose (mo:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv M);pose (ct:=ArithmeticStampCopyStorage.lift _ _ _ _ mv C).
 pose proof (ArithmeticRankedSubstitutionFrame.premises (frame req)) as old.
 assert (pr:(left J kind p0 ss * right J kind p0 ss)%type) by (unfold kind in *;destruct b,v;exact old).
 apply and_intro.
 - exact (ArithmeticStampCopySubstitution.substitute J p0 (ss 0)(ss 1)(ss 2)(ss 4)(ss 6)(first_flag kind ss)(rn f k)(rn f j)(rn f m)(rn f x)(rn f A) mo (base (frame req)) ct (fst pr) (and_left _ _ _ ii)).
 - exact (ArithmeticStampCopySubstitution.substitute J p0 (ss 0)(next q (ss 1))(ss 3)(ss 5)(ss 7)(second_flag kind ss)(next q (rn f k))(next q (rn f j))(next q (rn f m))(Var 0)(rn f B) mo (base (frame req)) ct (snd pr) (and_right _ _ _ ii)).
Qed.
End ArithmeticStructuralCopyChildren.
Print Assumptions ArithmeticStructuralCopyChildren.both.
