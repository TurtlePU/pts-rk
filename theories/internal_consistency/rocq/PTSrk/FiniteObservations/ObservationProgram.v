(** Finite EA observation checker. Private recursive calls refer to H.
    Only Natural (decoding the variable field) reads the original table R. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions
  ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction
  ArithmeticFiniteLeastRelation ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticPositiveClosureSyntax
  ArithmeticPositiveActions ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax ArithmeticHornInstanceSyntax ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticScopeConstructors
  ArithmeticPairDeductions ArithmeticQuantifierBlocks ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticLocalAssignments ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.

(** The argument order of Tree is selected label, environment, subject,
    result token and witness. The private Children call checks a witness
    list at the same subject against a domain. *)
Definition sort_rule := Rule (make Tree
  [Var 0;Var 1;unary TSort (Var 0);atom NZero;atom CSort] [] []) 0.
Definition var_rule := Rule (make Tree
  [Var 0;Var 1;unary TVar (Var 2);Var 3;atom CVar]
  [invoke Lookup [Var 1;Var 4;Var 3];invoke Natural [Var 2;Var 4]] []) 1.
Definition lam_rule := Rule (make Tree
  [Var 0;Var 1;binary TLam (Var 2) (Var 3);pair_term (Var 4) (Var 5);unary CAbstraction (Var 6)]
  [invoke Tree [Var 0;binary GExtend (Var 1) (Var 4);Var 3;Var 5;Var 6]] []) 1.
Definition app_rule := Rule (make Tree
  [Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 4;pair_term (Var 5) (pair_term (Var 6) (Var 7))]
  [invoke Context [Var 5];invoke Tree [Var 0;Var 1;Var 2;pair_term (Var 5) (Var 4);Var 6];
   invoke Children [Var 0;Var 1;Var 3;Var 5;Var 7]] []) 3.
Definition args_nil := Rule (make Children
  [Var 0;Var 1;Var 2;atom GEmpty;atom GEmpty] [] []) 0.
Definition args_cons := Rule (make Children
  [Var 0;Var 1;Var 2;pair_term (Var 3) (Var 4);pair_term (Var 5) (Var 6)]
  [invoke Tree [Var 0;Var 1;Var 2;Var 3;Var 5];invoke Children [Var 0;Var 1;Var 2;Var 4;Var 6]] []) 2.
Definition lookup_first := Rule (make Lookup [binary GExtend (Var 1) (Var 0);Zero;Var 2]
  [invoke Maximum [Var 0;Var 2]] []) 1.
Definition lookup_next := Rule (make Lookup [binary GExtend (Var 1) (Var 0);Succ (Var 2);Var 3]
  [invoke Lookup [Var 1;Var 2;Var 3]] []) 1.
Definition member_first := Rule (make Maximum [pair_term (Var 0) (Var 1);Var 0] [] []) 0.
Definition member_next := Rule (make Maximum [pair_term (Var 0) (Var 1);Var 2]
  [invoke Maximum [Var 1;Var 2]] []) 1.
Definition form_ground := Rule (make Scope [atom NZero] [] []) 0.
Definition form_arrow := Rule (make Scope [pair_term (Var 0) (Var 1)]
  [invoke Context [Var 0];invoke Scope [Var 1]] []) 2.
Definition domain_nil := Rule (make Context [atom GEmpty] [] []) 0.
Definition domain_cons := Rule (make Context [pair_term (Var 0) (Var 1)]
  [invoke Scope [Var 0];invoke Context [Var 1]] []) 2.

Definition heads := [sort_rule;var_rule;lam_rule;app_rule].
Definition program := heads ++ [args_nil;args_cons;lookup_first;lookup_next;member_first;member_next;
                               form_ground;form_arrow;domain_nil;domain_cons].
Definition model V R m H := least (operator program (shift_term V) (shift_term R) (shift_term m)) H (Succ V).
Definition observes V H a E t q d := fact H (Succ V) Tree [a;E;t;q;d].
Definition build_table G V R m :
 derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V)) (model (shift_term V) (shift_term R) (shift_term m) (Var 0))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator program (shift_term V) (shift_term R) (shift_term m)) (Succ V)
    (operator_bounded _ _ _ _)) as D.
  unfold ArithmeticPositiveActions.insert in D; rewrite (operator_rename program V R m S) in D; exact D.
Defined.

Lemma only_heads : plan Tree program heads.
Proof.
  unfold program,heads; cbn [List.app]; do 4 apply keep.
  repeat first [apply done|eapply discard; [reflexivity|discriminate|]].
Qed.

Definition inversion G V R m H a E t q d B
 (M : derives G (model V R m H)) (O : derives G (observes V H a E t q d))
 (cases : branches heads G V R m H (Succ V) (invoke Tree [a;E;t;q;d]) B) : derives G B.
Proof.
  eapply run; [exact cases|eapply (prune _ _ _ only_heads)].
  eapply member_instance; [exact M|eapply and_left; exact O|eapply and_right; exact O].
Defined.

Definition sort_observed G V R m H a E
 (M : derives G (model V R m H))
 (Room : derives G (Le (invoke Tree [a;E;unary TSort a;atom NZero;atom CSort]) V)) :
 derives G (observes V H a E (unary TSort a) (atom NZero) (atom CSort)).
Proof.
  eapply (ArithmeticRelativeHornConstruction.instance G program sort_rule 0 V R m H (Succ V)
    (fun i => match i with 0=>a | _=>E end)); [reflexivity|exact M| |..].
  - intros [|i] _. all: eapply transitive; [|exact Room].
    + exact (ArithmeticCallBounds.call_field G Tree [a;E;unary TSort a;atom NZero;atom CSort] 0).
    + exact (ArithmeticCallBounds.call_field G Tree [a;E;unary TSort a;atom NZero;atom CSort] 1).
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply eq_reflexivity.
  - apply successor_monotone,Room.
Defined.

Local Ltac get_field i :=
  lazymatch goal with
  | |- derives (matrix ?r ?R ?m ?H ?n (invoke Tree ?xs) :: ?C) _ =>
    let args := eval cbv beta iota delta [sort_rule var_rule lam_rule app_rule make body head] in (head (body r)) in
    lazymatch args with invoke Tree ?ys =>
      let F := fresh "field" in
      pose proof (argument _ r R m H n Tree ys xs i eq_refl (here C (matrix r R m H n (invoke Tree xs)))) as F;
      cbn [nth] in F; unfold ArithmeticClauseFormula.up in F;
      rewrite ?ArithmeticArgumentPruning.unary_rename, ?ArithmeticBinaryConstructors.binary_rename in F;
      exact F end
  end.

Theorem sort_inversion G V R m H a E b q d
 (M : derives G (model V R m H)) (O : derives G (observes V H a E (unary TSort b) q d)) :
 derives G (Eq a b).
Proof.
  eapply inversion; [exact M|exact O|].
  unfold heads; cbn [branches]; repeat split; unfold branch.
  { unfold ArithmeticQuantifierBlocks.raise; cbn [rename_formula].
    eapply ArithmeticEquality.transitivity; [apply symmetry; get_field 0|].
    eapply ArithmeticTreeDeductions.unary_injective; get_field 2. }
  all: apply false_elim; eapply ArithmeticTreeDeductions.unary_distinct;
    [|get_field 2]; discriminate.
Defined.

Print Assumptions build_table.
Print Assumptions sort_observed.
Print Assumptions sort_inversion.
