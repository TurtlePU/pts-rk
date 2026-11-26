(** A neutral application with variable operator and operand, for arbitrary
    application-free classifier components. The original result inherits their grammar. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedPathDeclarationProductSite ArithmeticFusedPathDeclarationProductClock ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationProductChildren ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticTypingOffsetParameters ArithmeticTypedSourcePackets ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticCallBounds
 ArithmeticFusedPathDeclarationProductInduction ArithmeticFusedPathDeclarationProductFormation ArithmeticFusedPathDeclarationProductTrees ArithmeticFusedPathDeclarationTreeRead ArithmeticFactTransport ArithmeticBinderSkeletonCertified ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicLambdaReturn ArithmeticCapturedInnerReadCases ArithmeticBinderSkeletonGrammar ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationHiddenRank
 ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSortedChildren
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedCompactVariableOrigin ArithmeticAuxiliaryTypingConstructors ArithmeticTypingRowDescent ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationTreeApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module D:=ArithmeticFusedPathDeclarationProductSite.ArithmeticFusedPathDeclarationProductSite. Module H:=ArithmeticFusedPathDeclarationProductClock.ArithmeticFusedPathDeclarationProductClock.
Module R:=ArithmeticFusedPathDeclarationProductRanks.ArithmeticFusedPathDeclarationProductRanks. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields.
Local Abbreviation op:=ArithmeticCapturedBinderRows.row. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let x:=fresh in pose proof(m _ h)as x;rewrite law in x;exact x.
Module I:=ArithmeticFusedPathDeclarationProductInduction.ArithmeticFusedPathDeclarationProductInduction. Module B:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module S:=ArithmeticFusedPathDeclarationSortRanks.ArithmeticFusedPathDeclarationSortRanks. Module A0:=ArithmeticFusedPathDeclarationApplicationSource.ArithmeticFusedPathDeclarationApplicationSource.
Module V:=ArithmeticFusedPathDeclarationNeutralVariables.ArithmeticFusedPathDeclarationNeutralVariables.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation pts:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Opaque iterate.
Module P:=ArithmeticFusedPathDeclarationProductFormation.ArithmeticFusedPathDeclarationProductFormation.
Module Tree:=ArithmeticFusedPathDeclarationProductTrees.ArithmeticFusedPathDeclarationProductTrees.
Local Abbreviation mem:=ArithmeticFiniteComprehension.member. Local Abbreviation model:=ArithmeticBinderSkeletonGrammar.model.
Definition at_evidence G Q K N F T A budget v r j n k C D0 u B b br db nb
 (sup:R.resources G Q K N F T A budget v r)(X:term)(grammar:derives G(model(normal_bound Q)X))(kept:derives G(mem X B))
 (fit:derives G(Le j(low Q)))(old:derives G(occ Q j(Succ n)C B(srt b)))(norm:derives G(nf N(Succ n)B))
 (read:derives G(op K n k u B br db nb))(window:derives G(win(ceil v)C D0))(depth:derives G(dep(r 0)k n))
 (point:derives G(ev Q F r n k C D0 u)):derives G(ty(dst F T A)n D0 nb(srt b)).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact point|];intros J g V m site.
 pose(s:=D.slots(rn g j)(rn g n)(rn g C)(rn g k)(rn g u)(rn g B)(rn g b)(rn g br)(rn g db)(rn g nb)(rn g D0)V).
 pose(basis:=R.later _ _ _ _ _ _ _ _ _ _ _ _ m sup).
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 eapply(Tree.subtree _ _ _ _ _ _ _ _ _ _ (rn g X)s basis ltac:(take m grammar ArithmeticBinderSkeletonGrammar.model_rename));[|take m kept ArithmeticFiniteSetActions.member_rename];unfold D.state;cbn [s D.slots nth];apply and_intro;[exact(m _ fit)|];apply and_intro.
   + pose proof(m _ old)as h;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
   + apply and_intro;[take m norm ArithmeticHereditaryNormalSyntax.normal_rename|];apply and_intro;[take m read ArithmeticCapturedBinderRows.row_ren|];apply and_intro;
     [pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w;exact w|apply and_intro;[exact(m _ depth)|exact site]].
Qed.
Theorem formed G Q K F T A budget v r p q root s D0 C j f arg U B0 c cv d dv x h script ur dr dh na br db nb
 (b:B.basis G Q F T A budget v r p q root s D0 C)(credit:derives G(Le(iterate 1200 v)budget))
 (mk:derives G(conditions K))(size:derives G(bp K(ceil v)))(X:term)(grammar:derives G(model(normal_bound Q)X))(ku:derives G(mem X U))(kb:derives G(mem X B0))(kt:derives G(mem X(s 5)))(fit:derives G(Le j(low Q)))
 (orig:derives G(A0.fields Q j(Succ(s 0))(s 1)f arg(s 5)U B0 c cv d dv x h script))
 (left:derives G(op K(s 0)(s 2)(s 3)U dr dh na))(shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 3;ur]))
 (right:derives G(op K(Succ(s 0))(Succ(s 2))ur B0 br db nb)):derives G(V.ranks(dst F T A)(s 0)D0 na nb(s 11)c d).
Proof.
 pose(oper:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ orig))).
 eapply(ArithmeticFusedPathDeclarationProductSource.normals G Q(Succ(s 0))(s 1)f U B0 _ (and_left _ _ _ (B.ready b))oper).
 intros J g N m mn nu nb0.
 unfold V.ranks;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 pose(step:=B.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ credit)as pay;cbn [rename_formula]in pay;rewrite iterate_rename in pay.
 pose proof(m _ mk)as mnK;rewrite conditions_rename in mnK. pose proof(m _ size)as price;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in price.
 pose(sup:=P.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step pay mnK price mn).
 pose(mq:=and_left _ _ _ (B.ready step)). pose(qsize:=P.compact_source _ _ _ (B.small step)).
 pose(funded:=P.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step pay mq qsize mq).
 pose proof(m _ grammar)as md;rewrite ArithmeticBinderSkeletonGrammar.model_rename in md.
 eapply(P.solved J(rename_parameters g Q)(rename_parameters g K)N(O.rename_parameters g F)(rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D0)(rn g C)(rn g j)
 (rn g f)(rn g arg)(rn g U)(rn g B0)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g h)(rn g script)(rn g ur)(rn g dr)(rn g dh)(rn g na)(rn g br)(rn g db)(rn g nb)
 step sup);
 [| | |exact(m _ fit)|take m orig A0.fields_ren|exact nu|exact nb0|take m left ArithmeticCapturedBinderRows.row_ren|take m shift fact_rename|take m right ArithmeticCapturedBinderRows.row_ren].
 - intros n k C1 E u a raw sc z;exact(at_evidence _ _ _ _ _ _ _ _ _ _ (rn g j)n k C1 E u(rn g U)a raw sc z sup(rn g X)md ltac:(take m ku ArithmeticFiniteSetActions.member_rename)).
 - intros n k C1 E u a raw sc z;exact(at_evidence _ _ _ _ _ _ _ _ _ _ (rn g j)n k C1 E u(rn g B0)a raw sc z sup(rn g X)md ltac:(take m kb ArithmeticFiniteSetActions.member_rename)).
 - intros n k C1 E u a raw sc z;exact(at_evidence _ _ _ _ _ _ _ _ _ _ (rn g j)n k C1 E u(rn g(s 5))a raw sc z funded(rn g X)md ltac:(take m kt ArithmeticFiniteSetActions.member_rename)).
Qed.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Definition choose G W U B0 Z (first:derives G(pure W U))(second:derives G(pure W B0))
 (go:forall J f X,mv G J f->derives J(model(rn f W)X)->derives J(mem X(rn f U))->derives J(mem X(rn f B0))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(ArithmeticBinderSkeletonGrammar.models G W)|].
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(m:=ArithmeticSourceModelWitnesses.under_binder G H);pose(h:=here K H)end.
 pose(cap:=and_left _ _ _ h). pose(gr:=and_right _ _ _ h). apply(go J S(Var 0)m gr);
 eapply ArithmeticBinderSkeletonCertified.at_table;[take m first ArithmeticBinderSkeletonCertified.pure_rename|exact cap|exact gr|take m second ArithmeticBinderSkeletonCertified.pure_rename|exact cap|exact gr].
Qed.
Definition original_result G Q j n C f arg T U B0 c cv d dv x h script X name
 (mq:derives G(conditions Q))(grammar:derives G(model(normal_bound Q)X))(kb:derives G(mem X B0))(variable:derives G(Eq arg(unary TVar name)))
 (orig:derives G(A0.fields Q j n C f arg T U B0 c cv d dv x h script)):derives G(mem X T).
Proof.
 assert(source:derives G(ty Q(Succ n)(xt C U)B0(srt d)))by(exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orig)))))).
 pose(size:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[Succ n;xt C U;B0;srt d]2 source).
 eapply(ArithmeticFusedPathDeclarationTreeRead.output G Q X B0 n Zero name x h T mq grammar size kb);apply and_intro;[|field orig].
 assert(subst:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;arg;B0;x]))by field orig.
 eapply ArithmeticFactTransport.transport;[|exact subst];repeat first[split|exact tt|apply eq_reflexivity|exact variable].
Qed.
Definition formed_inputs G Q K F T A budget v r p q root s D0 C j f arg U B0 c cv d dv x h script ur dr dh na br db nb
 (b:B.basis G Q F T A budget v r p q root s D0 C)(credit:derives G(Le(iterate 1200 v)budget))
 (mk:derives G(conditions K))(size:derives G(bp K(ceil v)))(pu:derives G(pure(normal_bound Q)U))(pb:derives G(pure(normal_bound Q)B0))(name:term)(variable:derives G(Eq arg(unary TVar name)))(fit:derives G(Le j(low Q)))
 (orig:derives G(A0.fields Q j(Succ(s 0))(s 1)f arg(s 5)U B0 c cv d dv x h script))
 (left:derives G(op K(s 0)(s 2)(s 3)U dr dh na))(shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 3;ur]))
 (right:derives G(op K(Succ(s 0))(Succ(s 2))ur B0 br db nb)):derives G(V.ranks(dst F T A)(s 0)D0 na nb(s 11)c d).
Proof.
 eapply(choose G(normal_bound Q)U B0 _ pu pb);intros J g X m grammar ku kb.
 unfold V.ranks;cbn[rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 pose(step:=B.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ credit)as pay0;cbn[rename_formula]in pay0;rewrite iterate_rename in pay0. pose proof(m _ size)as price;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in price.
 pose proof(m _ orig)as original;rewrite A0.fields_ren in original. pose proof(m _ variable)as lit;cbn[rename_formula]in lit;rewrite ArithmeticArgumentPruning.unary_rename in lit.
 eapply(formed J(rename_parameters g Q)(rename_parameters g K)(O.rename_parameters g F)(rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D0)(rn g C)
 (rn g j)(rn g f)(rn g arg)(rn g U)(rn g B0)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g h)(rn g script)(rn g ur)(rn g dr)(rn g dh)(rn g na)(rn g br)(rn g db)(rn g nb)step pay0 ltac:(take m mk conditions_rename)price X grammar ku kb);
 [eapply original_result;[exact(and_left _ _ _ (B.ready step))|exact grammar|exact kb|exact lit|exact original]|exact(m _ fit)|exact original|take m left ArithmeticCapturedBinderRows.row_ren|take m shift fact_rename|take m right ArithmeticCapturedBinderRows.row_ren].
Qed.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation ret:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Local Abbreviation var:=(unary TVar). Local Abbreviation parts:=A0.fields.
Theorem application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg
 (b:B.basis G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C)(sm:derives G(cfg Q K T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(frame q))(bounds:derives G(V.observer q v))
 (orig:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(raw Q(s 2)(s 3)f fl))(rawa:derives G(raw Q(s 2)(s 3)a ar))
 (seen:derives G(ret Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))
 (fit:derives G(Le j(low Q)))(ku:derives G(pure(normal_bound Q)U))(kb:derives G(pure(normal_bound Q)B)):derives G(ty(dst F T A)(s 0)D(s 8)(s 11)).
Proof.
 eapply(V.neutral_variables G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg b sm n u fund fq bounds orig rawf rawa seen var_f var_a).
 intros J g P ur dr br dh db na nb m mp size shift left right.
 pose(step:=B.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ orig)as rr;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in rr.
 pose proof(m _ var_a)as va;cbn [rename_formula]in va;rewrite ArithmeticArgumentPruning.unary_rename in va.
 eapply(formed_inputs J(rename_parameters g Q)P(O.rename_parameters g F)(rn g T)(rn g A)(rn g(ArithmeticFusedPathDeclarationAllocation.wide v))(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)
 (rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)ur dr dh na br db nb step ltac:(rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren;apply height_monotone;lia) mp size ltac:(take m ku ArithmeticBinderSkeletonCertified.pure_rename)ltac:(take m kb ArithmeticBinderSkeletonCertified.pure_rename)(rn g arg)va);
 [exact(m _ fit)|exact rr|exact left|exact shift|exact right].
Qed.
End ArithmeticFusedPathDeclarationTreeApplication.
Print Assumptions ArithmeticFusedPathDeclarationTreeApplication.application.
