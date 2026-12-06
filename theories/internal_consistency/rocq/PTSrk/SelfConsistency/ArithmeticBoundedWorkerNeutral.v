(** Every original neutral application constructs its destination computation.
    Source normality supplies the independent source-output scope bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticPolynomialWorkerScope ArithmeticPolynomialWorkerNeutral ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerOperations ArithmeticBoundedWorkerBounds.
Module ArithmeticBoundedWorkerNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerBounds.ArithmeticBoundedWorkerBounds.
Import ArithmeticPolynomialWorkerNeutral.ArithmeticPolynomialWorkerNeutral.
Definition construct G P q r n f u k g z (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;n;unary (kind_tag q) f;u;binary TApp (unary (kind_tag q) f) u]))
 (NF:derives G (normal P n (unary (kind_tag q) f))) (NU:derives G (normal P n u))
 (HK:derives G (Le k n)) (BG:derives G (Le g (range_bound P))) (BZ:derives G (Le z (range_bound P)))
 (SF:derives G (shifted P k (unary (kind_tag q) f) g)) (SU:derives G (shifted P k u z)) :
 derives G (application_witness P r (Succ n) g z k (binary TApp (unary (kind_tag q) f) u)).
Proof.
 pose proof (ArithmeticPolynomialWorkerScope.application G (source P) (scope_bound P) (scope_table P) r n _ u _ (source_conditions G P HM) (scope_model G P HM) (source_scope_cover G P HM) HF NF NU) as HS.
 eapply ArithmeticPolynomialWorkerNeutral.construct;
 [exact (transport_conditions G P HM)|exact (scope_model G P HM)|exact (destination_model G P HM)|exact (application_cover G P HM)|exact (composite_cover G P HM)|exact (ArithmeticBoundedWorkerOperations.shift_cover G P HM)|exact (output_cover G P HM)|exact HK|exact SF|exact SU|exact HS|exact (source_field G P Apply _ 0 HM HF)|exact (successor_bound G P n HM (ArithmeticBoundedWorkerOperations.source_field G P Apply _ 1 HF))|exact BG|exact BZ].
Defined.
End ArithmeticBoundedWorkerNeutral.
Print Assumptions ArithmeticBoundedWorkerNeutral.construct.
