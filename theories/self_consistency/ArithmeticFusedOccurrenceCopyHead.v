(** The same two origins for an application or a lambda returned by
    substitution. Inspect the output constructor of the actual raw rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticGroundHornSyntax ArithmeticContextInsertionSyntax ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticArgumentPruning
 ArithmeticConstructorInversion ArithmeticRankedSelectionOrigin ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopyHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition kind (b:bool):=if b then TLam else TApp.
Definition point b t x y:=Eq t(binary(kind b)x y).
Definition shape b t:=ArithmeticBoundedQuantifierBlocks.exists_block 2 t (point b (up 2 t)(Var 1)(Var 0)).
Lemma point_ren b t x y f:rename_formula f(point b t x y)=point b(rn f t)(rn f x)(rn f y).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_sub b t x y f:subst_formula f(point b t x y)=point b(st f t)(st f x)(st f y).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma shape_ren b t f:rename_formula f(shape b t)=shape b(rn f t).
Proof. unfold shape;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,ArithmeticBoundedClauseSyntax.up_rename;cbn [rename_term ArithmeticClauseRenaming.lift_many lift_rename];reflexivity. Qed.
Lemma shape_sub b t f:subst_formula f(shape b t)=shape b(st f t).
Proof. unfold shape;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,ArithmeticGroundHornSyntax.lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Definition shape_at G bit t x y (H:derives G(Eq t(binary(kind bit)x y))):derives G(shape bit t).
Proof.
 unfold shape;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>y|_=>x end)).
 - intros [|[|z]] B;try lia;eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact H|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|apply symmetry;exact H|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
 - rewrite point_sub,ArithmeticLocalAssignments.assign_up;exact H.
Defined.
Definition plan:ArithmeticArgumentPruning.plan Substitute 3 TApp (ArithmeticCheckerInversion.selected Substitute)[subst_selected;subst_application].
Proof. unfold ArithmeticCheckerInversion.selected;ArithmeticConstructorInversion.build_plan. Defined.
Theorem raw G bit W R k x t a b Z (M:derives G(ArithmeticCheckerFacts.model W R(Succ W)))
 (C:derives G(ArithmeticCheckerFacts.fact R(Succ W)Substitute[k;x;t;binary(kind bit)a b]))
 (use:forall K f c,ext G K f->derives K(Eq(rn f t)(var c))->derives K(ArithmeticCheckerFacts.fact(rn f R)(Succ(rn f W))Natural[c;rn f k])->
 derives K(Eq(rn f x)(binary(kind bit)(rn f a)(rn f b)))->derives K(rename_formula f Z))
 (keep:forall K f,ext G K f->derives K(shape bit(rn f t))->derives K(rename_formula f Z)):derives G Z.
Proof.
 destruct bit.
 - eapply (ArithmeticRankedSelectionOrigin.classify G W R k x t a b Z M C use).
   intros K f D F shifted mv data;eapply keep;[exact mv|eapply shape_at;eapply and_left;exact data].
 - pose (cases:=ArithmeticArgumentPruning.checker G Substitute 3 TApp _ plan W R (Succ W)[k;x;t;app a b](ArithmeticTreeCodes.pair_term a b)eq_refl M C).
   eapply ArithmeticHornCases.run;[|exact cases];split;[|split;[|exact tt]].
   + unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
     match goal with |-derives ?K _=>
     let pre:=constr:(ArithmeticClauseArguments.premise K subst_selected R (Succ W) (invoke Substitute [k;x;t;app a b])) in
     let arg:=constr:(ArithmeticClauseArguments.argument K subst_selected R (Succ W) Substitute [Var 0;Var 1;var(Var 2);Var 1][k;x;t;app a b]) in
     pose proof(arg 0 eq_refl (here _ _)) as ek;pose proof(arg 1 eq_refl(here _ _)) as ex;
     pose proof(arg 2 eq_refl(here _ _)) as et;pose proof(arg 3 eq_refl(here _ _)) as ev;
     pose proof(pre 1 Natural [Var 2;Var 0] ltac:(cbn;lia) eq_refl(here _ _)) as num end.
     eapply (use _ (fun i=>3+i)(Var 2));[apply ArithmeticSourceModelWitnesses.under_block|apply symmetry;exact et| |].
     * eapply ArithmeticFactTransport.transport;[|exact num];split;[apply eq_reflexivity|split;[exact ek|exact tt]].
     * eapply transitivity;[apply symmetry;exact ex|];cbn [nth] in ev;unfold up in ev;rewrite ArithmeticBinaryConstructors.binary_rename in ev;exact ev.
   + unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
     eapply (keep _ (fun i=>6+i));[apply ArithmeticSourceModelWitnesses.under_block|].
     eapply shape_at;apply symmetry;exact (ArithmeticClauseArguments.argument _ subst_application R(Succ W) Substitute
      [Var 0;Var 1;app(Var 2)(Var 3);app(Var 4)(Var 5)][k;x;t;app a b]2 eq_refl(here _ _)).
Qed.
End ArithmeticFusedOccurrenceCopyHead.
Print Assumptions ArithmeticFusedOccurrenceCopyHead.raw.
