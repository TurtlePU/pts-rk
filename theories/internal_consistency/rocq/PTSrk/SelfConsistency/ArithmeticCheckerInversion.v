(** Exact opcode views of the ORIGINAL 81-clause checker. The generic EA
    inversion retains local bounds and every original premise carrier guard. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  StructuralCodes ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticHornPruning
  ArithmeticGroundHornSyntax ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator ArithmeticFiniteComprehension.
Module ArithmeticCheckerInversion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticHornPruning.ArithmeticHornPruning
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.
Definition selected op := match op with
| Positive=>[positive_one;positive_even;positive_odd]
| Natural=>[natural_zero;natural_positive]
| Scope=>[scope_sort;scope_variable;scope_binder TPi;scope_binder TLam;scope_application]
| Context=>[context_empty;context_extend]
| Shift=>[shift_sort;shift_below;shift_above;shift_binder TPi;shift_binder TLam;shift_application]
| Substitute=>[subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
| Lookup=>[lookup_zero;lookup_successor]
| Maximum=>[maximum_left;maximum_right]
| Rule=>rules
| Children=>[children_nil;children_cons]
| Tree=>[tree_node]
| Binary=>binary_pair::map binary_atom all_tags
| ProofQuery=>[proof_query]
| BottomQuery=>[bottom_query]
| Code=>[code_bridge]
end.
Ltac build_plan :=
  lazymatch goal with
  | |- plan _ [] [] => apply done
  | |- plan _ (?c::?P) (?d::?Q) =>
      tryif constr_eq c d then (apply keep;build_plan)
      else (eapply discard;[reflexivity|discriminate|build_plan])
  | |- plan _ (_::_) [] => eapply discard;[reflexivity|discriminate|build_plan]
  end.
Definition selection op : plan op ArithmeticCheckerRules.program (selected op).
Proof.
  destruct op;unfold selected,ArithmeticCheckerRules.program,primitives,rules,all_tags;
    cbn [List.app map];build_plan.
Defined.
Definition invert G op V T n xs
  (HL:derives G (least (operator ArithmeticCheckerRules.program (shift_term V)) T n))
  (HB:derives G (Le (Succ (invoke op xs)) n)) (HM:derives G (member T (invoke op xs))) :
  derives G (program_at (selected op) V T n (invoke op xs)).
Proof. eapply member_selected;[apply selection|exact HL|exact HB|exact HM]. Defined.
End ArithmeticCheckerInversion.
Print Assumptions ArithmeticCheckerInversion.selection.
Print Assumptions ArithmeticCheckerInversion.invert.
