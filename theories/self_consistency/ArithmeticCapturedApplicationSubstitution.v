(** An application projects two standard substitutions with the same cutoff and replacement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView
 ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticPairDeductions.
Module ArithmeticCapturedApplicationSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation app:=(binary TApp).
Local Abbreviation sub Q k a b x:=(fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [k;a;b;x]).
Definition children G Q k a F A x X:=forall J f fr ar,move G J f->derives J (Eq (rn f x)(app fr ar))->
 derives J (sub (rename_parameters f Q)(rn f k)(rn f a)(rn f F) fr)->
 derives J (sub (rename_parameters f Q)(rn f k)(rn f a)(rn f A) ar)->derives J (rename_formula f X).
Theorem project G Q k a b F A x X (M:derives G (conditions Q))(E:derives G (Eq b(app F A)))(S:derives G (sub Q k a b x))
 (use:children G Q k a F A x X):derives G X.
Proof.
 assert (sf:derives G (sub Q k a (app F A) x)) by
 (eapply ArithmeticFactTransport.transport;[|exact S];repeat first [split|exact tt|apply eq_reflexivity|exact E]).
 pose proof (ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.AppNode _ _ k a F A x (original_model _ _ M) sf) as init.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact init];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?H::?K) _=>pose (g:=fun i=>3+i);pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G (syntax_bound Q) H);pose proof (here K H) as parts end.
 pose proof (and_left _ _ _ (and_right _ _ _ parts)) as link .
 eapply (use _ g (Var 2)(Var 1) m);[exact (and_left _ _ _ parts)|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parts)))|].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts)))];split;[apply eq_reflexivity|split;[apply symmetry;exact link|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Qed.
End ArithmeticCapturedApplicationSubstitution.
Print Assumptions ArithmeticCapturedApplicationSubstitution.project.
