(** Prune the six auxiliary offset clauses by their literal input tag.
    Binder annotations and both variable cases are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticHornProofs ArithmeticGroundHornSyntax ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeArgumentPruning ArithmeticOffsetShiftProgram.
Module ArithmeticOffsetShiftCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetShiftProgram.ArithmeticOffsetShiftProgram.
Definition leaf_rules (variable:bool):=if variable then [below_rule;above_rule] else [sort_rule].
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition leaf_selection variable : plan Shift 2 (leaf_tag variable) program (leaf_rules variable).
Proof.
 destruct variable.
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep,keep;
   eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];
   eapply discard;[reflexivity|reflexivity|cbn;lia|apply done].
 - apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];
   eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];
   eapply discard;[reflexivity|reflexivity|cbn;lia|apply done].
Defined.
Definition node_selection q : plan Shift 2 (tag q) program [node_rule q].
Proof.
 destruct q;
 (eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|]).
 - apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|apply done].
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep;eapply discard;[reflexivity|reflexivity|cbn;lia|apply done].
 - eapply discard;[reflexivity|reflexivity|cbn;lia|];eapply discard;[reflexivity|reflexivity|cbn;lia|];apply keep,done.
Defined.
Definition leaf_invert G variable W R m T n k d a u (HM:derives G (model W R m T n))
 (HF:derives G (fact T n k d (unary (leaf_tag variable) a) u)) :
 derives G (program_at (leaf_rules variable) W R m T n (query k d (unary (leaf_tag variable) a) u)).
Proof.
 eapply prune;[apply leaf_selection|reflexivity|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition node_invert G q W R m T n k d a b u (HM:derives G (model W R m T n))
 (HF:derives G (fact T n k d (binary (tag q) a b) u)) :
 derives G (program_at [node_rule q] W R m T n (query k d (binary (tag q) a b) u)).
Proof.
 eapply prune;[apply node_selection|reflexivity|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
End ArithmeticOffsetShiftCases.
Print Assumptions ArithmeticOffsetShiftCases.leaf_invert.
Print Assumptions ArithmeticOffsetShiftCases.node_invert.
