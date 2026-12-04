(** Recover the two scopes from the actual original proof's final rule.
    Variable lookup and dependent application use their original checker rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticScopeConstructors ArithmeticSubstitutionScope
 ArithmeticLookupScope ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax ArithmeticNumericConstructors
 ArithmeticNaturalFunctionality ArithmeticTypedSourceApplicationRules ArithmeticTreeDeductions ArithmeticEquality.
From SourceInduction Require PacketRows.
From ManuscriptFormationGraph Require CutClause RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation rn:=rename_term.
Local Abbreviation P:=Workspace.price.
Definition fields k(a:env):=match k with
 |RuleGraph.sort=>(unary TSort(a 4),unary TSort(nc 0))
 |RuleGraph.variable=>(unary TVar(a 4),a 6)
 |RuleGraph.product=>(binary TPi(a 4)(a 5),unary TSort(a 11))
 |RuleGraph.abstraction=>(binary TLam(a 4)(a 6),binary TPi(a 4)(a 5))
 |RuleGraph.application=>(binary TApp(a 6)(a 7),a 8)
 |RuleGraph.conversion=>(a 4,a 6)|_=>(Zero,Zero)end.
Definition pair W R n t A:=And(row W R Scope[n;t])(row W R Scope[n;A]).
Local Ltac unpack guard:=unfold RuleGraph.guard in guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_variable ArithmeticCheckerRules.rule_sort
 ArithmeticCheckerRules.rule_application ArithmeticCheckerRules.rule_conversion make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map
 ArithmeticClauseInvariant.formulas] in guard;rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard;cbn [map subst_term]in guard.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Lemma scope_fee G W:derives G(Le(ArithmeticScopeCarrier.scope_limit W)(P W)).
Proof. exact(Workspace.pay G(invoke Scope[Var 0;Var 0])(fun _=>W) W ltac:(vm_compute;lia)(fun _=>reflexive _ _)). Qed.
Lemma literal G W R S k a (ok:2<=RuleGraph.rank k<8)(raw:derives G(model W R(Succ W)))(dst:derives G(model(P W)S(Succ(P W))))
 (H:derives G(RuleGraph.guard W R k a))(tests:derives G(RuleGraph.tests k a))
 (st:derives G(Le(invoke Scope[a 2;fst(fields k a)])(P W)))(ty:derives G(Le(invoke Scope[a 2;snd(fields k a)])(P W))):
 (derives G(row W R Natural[a 0;a 2])*derives G(pair(P W)S(a 2)(fst(fields k a))(snd(fields k a))))%type.
Proof.
 pose(fee:=scope_fee G W).
 pose(copy:=fun op xs=>ArithmeticScopeCarrier.lift_fact G W(P W)R S op xs fee raw dst).
 destruct k;cbn [RuleGraph.rank]in ok;try lia;unpack H;split;try solve[pull H].
 all:apply and_intro.
 1,6: eapply(ArithmeticScopeConstructors.leaf G false);[exact dst|apply copy;pull H|apply eq_reflexivity|first[exact st|exact ty]].
 - eapply(ArithmeticScopeConstructors.leaf G false _ _ _ _ Zero);[exact dst| |apply eq_reflexivity|exact ty].
   apply ArithmeticNumericConstructors.zero;[exact dst|exact(Workspace.pay G(invoke Natural[Zero;Zero])(fun _=>W)W ltac:(vm_compute;lia)(fun _=>reflexive _ _))].
 - eapply(ArithmeticScopeConstructors.leaf G true);[exact dst|apply copy;pull H|exact(and_left _ _ _ tests)|exact st].
 - eapply ArithmeticLookupScope.scope_lookup;[exact fee|exact raw|exact dst|pull H|pull H].
 - eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.PiNode);[exact dst|apply copy;pull H|apply copy;pull H|exact st].
 - eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.LamNode);[exact dst|apply copy;pull H|apply copy;pull H|exact st].
 - eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.PiNode);[exact dst|apply copy;pull H|apply copy;pull H|exact ty].
 - eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact dst|apply copy;pull H|apply copy;pull H|exact st].
 - eapply(ArithmeticSubstitutionScope.scope_substitute G W(P W)R S(a 2)Zero(a 7)(a 5)(a 8));[exact fee|exact raw|exact dst|apply zero|pull H|apply copy;pull H|pull H].
 - apply copy;pull H.
 - apply copy;pull H.
Qed.
Lemma on_label G W R S d D t A n k a (ok:2<=RuleGraph.rank k<8)
 (shape:RuleGraph.label k a=tj(a 0)(a 1)(fst(fields k a))(snd(fields k a)))
 (eq:derives G(Eq(RuleGraph.label k a)(tj d D t A)))(raw:derives G(model W R(Succ W)))(dst:derives G(model(P W)S(Succ(P W))))
 (H:derives G(RuleGraph.guard W R k a))(tests:derives G(RuleGraph.tests k a))
 (num:derives G(row W R Natural[d;n]))(st:derives G(Le t W))(ty:derives G(Le A W)):derives G(pair(P W)S n t A).
Proof.
 rewrite shape in eq;destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eq)as [dep [ctx [tm cl]]].
 assert(nd:derives G(row W R Natural[a 0;a 2])).
 { destruct k;cbn [RuleGraph.rank]in ok;try lia;unpack H;pull H. }
 pose(nn:=ArithmeticNaturalFunctionality.natural_unique G W R d _ n raw(two_equal _ _ _ _ _ _ _ _ dep(eq_reflexivity _ _)nd)num).
 pose(nb:=Workspace.field _ _ _ _ _ 1 nd).
 assert(pay:forall x y,derives G(Eq x y)->derives G(Le y W)->derives G(Le(invoke Scope[a 2;x])(P W))).
 { intros x y xy old;apply ArithmeticScopeCarrier.head_bound with(B:=W);[apply scope_fee|exact nb|].
   eapply left_equality;[exact(ArithmeticEquality.symmetry _ _ _ xy)|exact old]. }
 pose(answer:=snd(literal _ _ _ _ _ _ ok raw dst H tests(pay _ _ tm st)(pay _ _ cl ty))).
 exact(and_intro _ _ _ (two_equal _ _ _ _ _ _ _ _ nn tm(and_left _ _ _ answer))(two_equal _ _ _ _ _ _ _ _ nn cl(and_right _ _ _ answer))).
Qed.

Theorem from_tree G W R S q d D t A n(raw:derives G(model W R(Succ W)))(dst:derives G(model(P W)S(Succ(P W))))
 (source:derives G(row W R Tree[q;tj d D t A]))(num:derives G(row W R Natural[d;n])):derives G(pair(P W)S n t A).
Proof.
 assert(st:derives G(Le t W))by(PacketRows.in_label source).
 assert(ty:derives G(Le A W))by(PacketRows.in_label source).
 eapply(CutClause.tree _ _ _ _ _ _ raw source);intros k J f a cs m eq key kids guards tests.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ dst)as dm;rewrite model_rename in dm.
 pose proof(m _ num)as nr;rewrite fact_rename in nr.
 unfold pair;cbn [rename_formula];rewrite !fact_rename;rewrite ArithmeticTypedSourceTreeViews.tj_rename in eq.
 destruct k;first[lazymatch type of guards with derives _ (RuleGraph.guard _ _ ?kind ?reg)=>exact(on_label _ _ _ _ _ _ _ _ _ kind reg ltac:(cbn[RuleGraph.rank];lia)eq_refl eq src dm guards tests nr(m _ st)(m _ ty))end|
 apply false_elim;first[eapply(ArithmeticTreeDeductions.unary_distinct _ GEmpty CVar);[discriminate|exact eq]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact eq]]].
Qed.
Print Assumptions from_tree.
