(** Structural laws for an EA formula built from named atomic predicates.
    Clients register the laws of their own atoms locally. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax
  ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.

Create HintDb ea_formula.
#[export] Hint Rewrite ArithmeticBoundedClauseSyntax.all_block_rename
  ArithmeticUniversalBlocks.block_subst ArithmeticBoundedClauseSyntax.up_rename
  ArithmeticGroundHornSyntax.lifted_up : ea_formula.

Ltac ea_formula_action :=
  cbn [rename_formula subst_formula];
  autorewrite with ea_formula;
  reflexivity.

Ltac ea_block_with body_laws :=
  first [ rewrite ArithmeticBoundedClauseSyntax.all_block_rename
        | rewrite ArithmeticUniversalBlocks.block_subst ];
  body_laws;
  autorewrite with ea_formula;
  cbn [rename_term subst_term ArithmeticClauseRenaming.lift_many lift_rename
       ArithmeticGroundHornSyntax.lifts lift_subst];
  reflexivity.

Ltac ea_block body_law := ea_block_with ltac:(rewrite body_law).

Create HintDb ea_bounds.
#[export] Hint Resolve bounded_imp bounded_and bounded_eq bounded_le : ea_bounds.
Ltac ea_formula_bounded := solve [auto 6 with ea_bounds].
