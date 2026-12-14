(** Evaluate the shifted abstraction on the fresh variable. The actual shift
    of the whole abstraction supplies its two hidden fields. The original
    adjacent insertion/deletion theorem constructs the beta substitution. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticScopeViews ArithmeticShiftScope ArithmeticShiftNodeView ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticSourceModelWitnesses
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax
 ArithmeticCallArguments.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From BinderConstruction Require Index Recover.
From AgreementIntegration Require Import AgreementSelectorEvaluation AgreementSelectorBeta AgreementApplicationResult AgreementSymbolicProjection
 AgreementSelectorPath AgreementSelectorTails AgreementProjectedRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Definition fresh:=var(nc 0).
Definition open_at G B S W R V K n b ys
 (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))(out:derives G(TypingProgram.model V R(Succ W)K))
 (le:derives G(Le B W))(replace:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(space:derives G(Le(tier 2 W)V))
 (num:derives G(fact S(Succ B)Natural[nc 0;Zero]))(arg_room:derives G(Le(invoke Scope[Succ n;fresh])B))
 (body_room:derives G(Le(invoke Scope[Succ n;ys])B))(body:derives G(scope S B n(lam dummy b)))(image:derives G(lift S B(lam dummy b)ys)):
 derives G(witness V K(Succ n)(ap ys fresh)b).
Proof.
 pose(arg:=ArithmeticScopeConstructors.leaf G true B S(Succ n)(nc 0)Zero small num
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (ArithmeticOrderDeductions.zero G n))arg_room).
 pose(src:=ArithmeticShiftScope.scope_shift _ _ _ _ _ _ _ small body image body_room).
 pose(view:=ArithmeticShiftNodeView.node_view _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ small image).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise.
 rewrite witness_ren.
 match goal with |-derives (?F::?J) _=>pose(H:=here J F);pose(mv:=ArithmeticSourceModelWitnesses.under_block 2 G B F)end.
 pose(root:=and_left _ _ _ H);pose(shifted:=and_right _ _ _ (and_right _ _ _ H)).
 pose proof(mv _ small)as sm;pose proof(mv _ large)as lg;rewrite model_rename in sm,lg.
 pose proof(mv _ out)as M;rewrite model_ren in M.
 pose proof(mv _ src)as source;pose proof(mv _ arg)as arg';pose proof(mv _ num)as num';rewrite fact_rename in source,arg',num'.
 pose proof(mv _ space)as sp;cbn [rename_formula] in sp;rewrite tier_ren in sp.
 pose proof(mv _ replace)as sr;cbn [rename_formula] in sr;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in sr.
 pose(f:=fun i=>2+i).
 match goal with |-derives ?J _=>assert(lam_scope:derives J (scope(rename_term f S)(rename_term f B)(Succ(rename_term f n))(lam (Var 1)(Var 0)))) end.
 { eapply two_equal;[apply eq_reflexivity|exact root|exact source]. }
 pose(fields:=ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ sm lam_scope).
 pose(index:=Index.put _ _ _ Zero fresh (nc 0)(eq_reflexivity _ _) (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ le)sm lg num')).
 pose(sub:=Recover.construct _ _ _ _ _ (Succ(rename_term f n))Zero fresh (rename_term f b)(Var 0) sm lg (mv _ le) sr index arg'
 (and_right _ _ _ fields)(ArithmeticOrderDeductions.zero _ _)shifted).
 pose(reach:=ArithmeticOrderDeductions.transitive _ _ _ _ (tiers _ _ 1 2 ltac:(lia))sp).
 pose(ctx:=contract_row _ _ _ _ _ _ _ _ _ _ M reach
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ le)sm lg(and_left _ _ _ fields))
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ le)sm lg(and_right _ _ _ fields))
 (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv _ le)sm lg arg')sub).
 destruct(single _ _ _ _ _ _ 2 M sp 1 _ _ ltac:(lia)(begin_beta _ _ _ _ _ _ _ _ _ ctx))as [w [row0 price]].
 apply(seal _ _ _ _ w);eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact row0].
 unfold ap;rewrite ArithmeticBinaryConstructors.binary_rename.
 apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact root|apply eq_reflexivity].
Qed.
Print Assumptions open_at.
