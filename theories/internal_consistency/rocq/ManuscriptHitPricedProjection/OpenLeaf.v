(** Evaluate the shifted abstraction on the fresh variable. The actual shift
    of the whole abstraction supplies its two hidden fields. The original
    adjacent insertion/deletion theorem constructs the beta substitution. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticScopeViews ArithmeticShiftScope ArithmeticShiftNodeView ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticSourceModelWitnesses
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticModelCarrier ArithmeticRawSubstitutionModelSyntax
 ArithmeticCallArguments.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From BinderConstruction Require Index Recover.
From AgreementIntegration Require Import AgreementSelectorEvaluation AgreementSelectorBeta AgreementApplicationResult AgreementSymbolicProjection
 AgreementSelectorPath AgreementSelectorTails AgreementProjectedRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
From AgreementIntegration Require Import AgreementOpenAbstraction.
From ManuscriptProjectionCost Require SelectorRows SelectorKey Prices.
From ManuscriptUntaggedEquality Require Sites.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTreeCodes ArithmeticCallBounds.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
From ManuscriptPricedJoin Require Pair Key.
From ManuscriptHitPricedProjection Require Join.
From ManuscriptPassCertificateCost Require Double.
From AgreementIntegration Require Import AgreementOpenAbstraction.
Local Abbreviation Q:=Double.ceiling.
Definition fresh_shape:=Key.unary_key TVar (Key.symbol NZero).
Lemma fresh_price G g : derives G(Le fresh(Key.cap 5 g)).
Proof. apply(Key.paid fresh_shape G (fun _=>Zero)g);intro;apply ArithmeticOrderDeductions.zero. Qed.
Definition beta_shape:=Key.unary_key EReduce (Key.unary_key SContract
 (Key.pair(Key.field 0)(Key.pair(Key.field 1)(Key.field 2)))).
Lemma leaf_price G A b g (a:derives G(Le A(Q g)))(t:derives G(Le b(Q g))):
 derives G(Le(unary EReduce(ticket A b fresh))(Q(Join.side_height g))).
Proof.
 pose(fees:=fun i=>if Nat.eqb i 2 then 5 else 0).
 eapply ArithmeticOrderDeductions.transitive;[apply (Key.bound beta_shape G (fun i=>nth i[A;b;fresh]Zero) fees g)|].
 - intros [|[|[|i]]];cbn[nth];first[exact a|exact t|apply fresh_price|destruct i;apply ArithmeticOrderDeductions.zero].
 - apply Pair.grow;vm_compute;lia.
Qed.
Definition open_at G B S W R V K n b ys g
 (small:derives G(model B S(Succ B)))(large:derives G(model W R(Succ W)))(out:derives G(TypingProgram.model V R(Succ W)K))
 (le:derives G(Le B W))(replace:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target B)W))(space:derives G(Le(tier 2 W)V))
 (num:derives G(fact S(Succ B)Natural[nc 0;Zero]))(arg_room:derives G(Le(invoke Scope[Succ n;fresh])B))
 (body_room:derives G(Le(invoke Scope[Succ n;ys])B))(body:derives G(scope S B n(lam dummy b)))(image:derives G(lift S B(lam dummy b)ys))
 (ly:derives G(Le ys(Q g))):
 derives G(Sites.answer V K(Q(Join.side_height g))(Succ n)(ap ys fresh)b).
Proof.
 pose(arg:=ArithmeticScopeConstructors.leaf G true B S(Succ n)(nc 0)Zero small num
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (ArithmeticOrderDeductions.zero G n))arg_room).
 pose(src:=ArithmeticShiftScope.scope_shift _ _ _ _ _ _ _ small body image body_room).
 pose(view:=ArithmeticShiftNodeView.node_view _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ small image).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise.
 rewrite Sites.answer_ren.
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
 pose(step:=SelectorRows.reduce _ _ _ _ _ _ 2 M sp 1 _ _ ltac:(lia)(begin_beta _ _ _ _ _ _ _ _ _ ctx)).
 pose(row0:=fst(projT2 step)).
 apply(Sites.put _ _ _ _ _ _ _ (unary EReduce(ticket(Var 1)(Var 0)fresh))).
 - apply (leaf_price _ (Var 1)(Var 0)(rename_term f g)).
   all:eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticCallBounds.forget_successor;
    first[apply(ArithmeticBinaryConstructors.first_bound _ TLam (Var 1)(Var 0))|apply(ArithmeticBinaryConstructors.second_bound _ TLam (Var 1)(Var 0))]|
    eapply ArithmeticOrderDeductions.left_equality;[exact root|exact(mv _ ly)]].
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity| |apply eq_reflexivity|exact row0].
 unfold ap;rewrite ArithmeticBinaryConstructors.binary_rename.
 apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact root|apply eq_reflexivity].
Qed.
Print Assumptions open_at.

From AgreementIntegration Require Import AgreementErasedScope AgreementProductSelectors AgreementSelectorScope AgreementOpenedCodomain AgreementProductView.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition endpoint G p n a b A B L v g (h:supply G p)(P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)
 (ly:derives G(Le(v 12)(Q g))):
 derives G(Sites.answer(p 9)(p 10)(Q(Join.side_height g))(Succ n)(ap(v 12)fresh)(v 10)).
Proof.
 pose(cost:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ (ArithmeticAdditionCancellation.extend_right G (p 0)(p 2))) (allocate _ _ h)).
 pose(cod:=AgreementErasedScope.scope _ _ _ _ _ _ _ (source _ _ h)(original _ _ h)(small _ _ h)(include_small _ _ h)cost(digits _ _ h)
 _ _ _ (codomain_row _ _ _ _ _ _ _ _ _ _ _ _ P)).
 pose(lam:=AgreementProductSelectors.abs_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ P (small _ _ h)(allocate _ _ h)(digits _ _ h)cod).
 pose(regs:=AgreementProductSelectors.bounded_slots _ _ _ _ _ _ _ _ _ _ _ _ P).
 pose(addr:=AgreementSelectorScope.head G (p 4)(Add(p 0)(p 2)) _ regs (allocate _ _ h)).
 eapply(open_at _ _ _ _ _ _ _ _ _ _ _ (small _ _ h)(large _ _ h)(compared _ _ h)(include_large _ _ h)(substitution _ _ h)).
 - exact(transitive _ _ _ _ (tiers _ _ 2 11 ltac:(lia))(evaluation _ _ h)).
 - exact(natural_row _ 5 _ _ (small _ _ h)(digits _ _ h)0 ltac:(vm_compute;lia)).
 - exact(addr (Succ(Var 0))fresh ltac:(vm_compute;lia)).
 - exact(addr (Succ(Var 0))(Var 4)ltac:(vm_compute;lia)).
 - exact lam.
 - exact(AgreementProductSelectors.sy _ _ _ _ _ _ _ _ _ _ _ _ _ _ P (original _ _ h)(small _ _ h)(include_small _ _ h)).
 - exact ly.
Qed.
Print Assumptions endpoint.
