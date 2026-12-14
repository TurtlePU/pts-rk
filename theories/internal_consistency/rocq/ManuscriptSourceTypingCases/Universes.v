(** Regularity for a universe classifier, with the original context witness. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTypingCases Require OriginalNode.
From ManuscriptMeasuredBinder Require Bank Node Projection.
From ManuscriptMeasuredRules Require Generic Classifier Stronger Ports Propagation.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptShiftInduction Require Emit.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors ArithmeticTermTowerBounds
 ArithmeticTypedSourceContextOrigin ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticSuccessorDeductions.
Import ArithmeticTreeCodes.ArithmeticTreeCodes ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rich:=Classifier.joint.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:= (unary TSort).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition regs d D n u i:=fun k=>nth k[d;D;n;Zero;u;i]Zero.
Ltac open_guard r h:=unfold RuleGraph.guard in h;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 r make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h)in pull x].

Theorem save G W R lo out d D n u i p c (a:=regs d D n u i)
 (M:derives G(model W R(Succ W)))(inc:le G W lo)(pay:le G(it 2442 lo)out)
 (depth:derives G(rr W R Natural[d;n]))(ctx:derives G(rr W R Context[n;D]))
 (idx:(derives G(rr W R Natural[u;i])+((u=nc 0)*(i=Zero)))%type)
 (tree:derives G(rr W R Tree[p;cj d D]))(within:le G(Succ p)c)(bound:le G c lo):
 derives G(Side.saved out(tj d D(U u)(U(nc 0)))c).
Proof.
 apply(OriginalNode.save G W R lo out RuleGraph.sort a[p]p c M inc pay eq_refl (tree,tt)).
 - intros [|j] v mem;[injection mem as <-;apply reflexive|destruct j;discriminate].
 - exact within.
 - exact bound.
 - pose(low:=transitive _ _ _ _ inc (ArithmeticTermTowerBounds.increasing 512 G lo)).
   change(it 512 lo)with(Node.field lo)in low.
   destruct idx as [num|[-> ->]];intros [|[|[|[|[|[|k]]]]]]; unfold a,regs;cbn[nth];
    first[apply zero|destruct k;apply zero|eapply transitive;[|exact low];
    multimatch goal with H:derives _ (fact _ _ _ _) |- _ =>
      first[exact(Workspace.field _ _ _ _ _ 0 H)|exact(Workspace.field _ _ _ _ _ 1 H)]end].
 - intros J f mv S target.
   pose proof(mv _ M)as src;rewrite model_rename in src.
   pose(grow:=transitive _ _ _ _(mv _ inc)(Node.low _ (rn f lo))).
   pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs grow src target).
   pose proof(mv _ depth)as dn;pose proof(mv _ ctx)as cx;rewrite fact_rename in dn,cx.
   assert(nu:derives J(rr (Bank.width(rn f lo)) S Natural[rn f u;rn f i])).
   { destruct idx as [num|[-> ->]].
     - apply copy;pose proof(mv _ num)as z;rewrite fact_rename in z;exact z.
     - apply ArithmeticNumericConstructors.zero;[exact target|].
       change(invoke Natural[Zero;Zero])with(subst_term(fun _=>rn f lo)(invoke Natural[Zero;Zero])).
       eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;intros;apply reflexive|].
       apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
   unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_sort
    make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
   rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
   exact(and_intro _ _ _ (copy _ _ dn)(and_intro _ _ _ (copy _ _ cx)(and_intro _ _ _ nu(eq_reflexivity _ _)))).
 - apply eq_reflexivity.
Qed.
Theorem sort:Generic.at_rule rich RuleGraph.sort.
Proof.
 intros G W R lo out a [|p [|more tail]] len M root guard credit;try discriminate.
 pose(t:=Stronger.forget _ _ _ _ _ _ _ _ len root credit).
 pose(row:=and_left _ _ _(Ports.child _ _ _ _ _ _ _ _ 0 len ltac:(cbn;lia)t)).
 pose(inc:=and_left _ _ _ t).
 apply Propagation.at_typing;apply(Joint.typing _ _ _ _ _ _ _ (nc 0)).
 open_guard ArithmeticCheckerRules.rule_sort guard.
 eapply(save _ W R lo out (a 0)(a 1)(a 2)(nc 0)Zero p _ M inc(and_left _ _ _(and_right _ _ _ t))).
 - pull guard.
 - pull guard.
 - right;split;reflexivity.
 - exact row.
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;apply(ManuscriptArithmeticDecoration.RuleStorage.component [p] 0 G)|apply Projection.last].
 - exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 root)inc).
Qed.
Print Assumptions sort.

Theorem product:Generic.at_rule rich RuleGraph.product.
Proof.
 intros G W R lo out a [|p [|q [|s tail]]] len M root guard credit;try discriminate.
 pose(t:=Stronger.forget _ _ _ _ _ _ _ _ len root credit).
 pose(row:=and_left _ _ _(Ports.child _ _ _ _ _ _ _ _ 0 len ltac:(cbn;lia)t)).
 pose(inc:=and_left _ _ _ t).
 pose(found:=ArithmeticTypedSourceContextOrigin.present G W R p ArithmeticTypedSourceContextOrigin.type_case
   (a 0)(a 1)(pair_term(a 4)(U(a 6)))M row).
 eapply(ArithmeticTypedSourceContextOrigin.with_found _ _ _ _ _ _ _ found);intros J f y move before ctx_tree.
 rewrite PacketSchedule.packet_ren,ManuscriptFormationGraph.CutClause.label_ren,Emit.digit_ren.
 apply Propagation.at_typing;apply(Joint.typing _ _ _ _ _ _ _ (nc 0)).
 pose proof(move _ guard)as gd;rewrite Generic.guards in gd;open_guard ArithmeticCheckerRules.rule_product gd.
 pose proof(move _ M)as src;rewrite model_rename in src.
 eapply(save J (rn f W)(rn f R)(rn f lo)(rn f out)(rn f(a 0))(rn f(a 1))(rn f(a 2))(rn f(a 11))(rn f(a 10))y _ src(move _ inc)).
 - pose proof(move _ (and_left _ _ _(and_right _ _ _ t)))as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid;exact paid.
 - pull gd.
 - pull gd.
 - left;pull gd.
 - exact ctx_tree.
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact before|].
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;apply(RuleStorage.component [rn f p;rn f q] 0 J)|apply Projection.last].
 - pose proof(move _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 root)inc))as bound;cbn [rename_formula nth]in bound;
   rewrite Emit.digit_ren in bound;exact bound.
Qed.
Print Assumptions product.
