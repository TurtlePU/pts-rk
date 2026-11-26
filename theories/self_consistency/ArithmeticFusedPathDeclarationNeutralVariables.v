(** At a neutral application of a variable to a variable, original source
    typing and the two physical child reads construct both target child
    typings. Only formation of domain, codomain and result is used below. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationFunded
 ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationCompact ArithmeticFusedPathDeclarationCompactStep ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicCapturedFrontier
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationNeutral ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationSquareRows
 ArithmeticCapturedBinderRows ArithmeticCapturedInnerReadCases ArithmeticNormalHistorySyntax ArithmeticNeutralTraceReadback ArithmeticParallelPassObservation ArithmeticTermTowerBounds
 ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSite.
Module ArithmeticFusedPathDeclarationNeutralVariables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation sub Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation parts:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation neutral:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Local Abbreviation fields:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation var:=(unary TVar). Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation ext:=(binary GExtend). Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition observer (q:nat->term)v:=And(Le(q 0)(iterate 650 v))(And(Le(q 2)(iterate 650 v))(Le(q 4)(iterate 650 v))).
Lemma observer_ren q v g:rename_formula g(observer q v)=observer(ren g q)(rn g v).
Proof. unfold observer;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Definition shared G v w p (within:derives G(Le w(iterate 48 v))):derives G(observer(ArithmeticTypedSourceParallelContractum.shared w p)v).
Proof.
 pose(gr:=ArithmeticTypedSourceSuperReplayHeight.graph G w). pose(sy:=ArithmeticTypedSourceSuperReplayHeight.syntax G w). pose(fo:=ArithmeticTypedSourceGreedyReplay.forms_price G w).
 unfold observer;apply and_intro;[eapply transitive;[exact gr|]|apply and_intro;[eapply transitive;[exact sy|]|eapply transitive;[exact fo|]]].
 all:eapply transitive;[apply monotone;exact within|rewrite <-iterate_add;apply height_monotone;lia].
Qed.
Definition origin G Q F T A budget v r p q root s D C (b:H.basis G Q F T A budget v r p q root s D C)
 (n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3))):(derives G(Le(s 2)(s 0))*sc G(s 0)(s 3))%type.
Proof.
 pose(window:=and_left _ _ _ (and_right _ _ _ (H.start b))). pose(pt:=ArithmeticFusedPathDeclarationCompactStep.initial G Q F T A budget r(root 1)(H.ready b)).
 pose(tr:=ArithmeticFusedPathDeclarationCompact.transport G Q F(r 0)Zero(root 1)(r 1)(r 2)(root 0)(root 2)(root 1)(r 1)(root 3)
 n(symmetry _ _ _ (H.cut0 b))(eq_reflexivity _ _)(eq_reflexivity _ _)u(and_intro _ _ _ window pt)).
 pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))). pose(st:=ArithmeticFusedPathDeclarationCompact.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (H.ready b)(H.frame b)tr hit).
 split;[field st|exists(O.scope_bound F),(O.scope_table F);split;[apply ArithmeticTypingOffsetModels.scope_original;exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (H.ready b)))))|field st]].
Qed.
Definition ranks Z n D A B z c d:=And(ty Z n D A(sort c))(And(ty Z(Succ n)(ext D A)B(sort d))(ty Z n D z(sort d))).
Definition applications G Z (s:nat->term)D v U B c d:=forall J g K ur ar br da db na nb,mv G J g->derives J(conditions K)->derives J(bp K(iterate 1150(rn g v)))->
 derives J(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;rn g(s 3);ur])->derives J(row K(rn g(s 0))(rn g(s 2))(rn g(s 3))(rn g U)ar da na)->derives J(row K(Succ(rn g(s 0)))(Succ(rn g(s 2)))ur(rn g B)br db nb)->
 derives J(ranks(rename_parameters g Z)(rn g(s 0))(rn g D)na nb(rn g(s 11))(rn g c)(rn g d)).
Definition actual G Q F T A budget v r p q root s D C j f a U B c cv d dv x hc ha fl ar w arg K ur dr br da db na nb
 (b:H.basis G Q F T A budget v r p q root s D C)(fund:derives G(pay Q(dst F T A)))(fq:derives G(fr q))(bounds:derives G(observer q v))
 (k:derives G(Le(s 2)(s 0)))(su:sc G(s 0)(s 3))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawa:derives G(sub Q(s 2)(s 3)a ar))
 (seen:derives G(neutral Q(s 0)fl ar(s 7)(s 8)w))(var_a:derives G(Eq a(var arg)))(mk:derives G(conditions K))(small:derives G(bp K(iterate 1150 v)))
 (fun_ty:derives G(ty(dst F T A)(s 0)D(w 3)(pi na nb)))(shift:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;s 3;ur]))
 (dom:derives G(row K(s 0)(s 2)(s 3)U dr da na))(cod:derives G(row K(Succ(s 0))(Succ(s 2))ur B br db nb))
 (form:derives G(ranks(dst F T A)(s 0)D na nb(s 11)c d)):derives G(ty(dst F T A)(s 0)D(s 8)(s 11)).
Proof.
 pose(state:=and_left _ _ _ (H.physical b)). pose(window:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (H.physical b)))).
 pose(mq:=and_left _ _ _ (H.ready b)). pose(mz:=and_left _ _ _ (and_right _ _ _ (H.ready b))). pose(mr:=original_model _ _ mk).
 pose(arg_ty:=H.child G Q F T A budget v r p q root s D C K a arg U ar(w 1)(w 4)dr da na b mk small
 (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ src))))(and_intro _ _ _ rawa(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ seen))))dom var_a).
 pose(obs:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)))).
 assert(lim:derives G(fields q(s 12)v))by(apply and_intro;[field bounds|apply and_intro;[field bounds|apply and_intro;[field bounds|eapply transitive;[exact(and_left _ _ _ (and_right _ _ _ obs))|field bounds]]]]).
 eapply(ArithmeticFusedPathDeclarationFunded.application G Q(dst F T A)K p q s v D j f a U B c cv d dv x hc ha fl ar w br nb db ur na mq mz mk(H.inside b)fund fq(H.funds b)(H.small b)small lim state window k su src rawa seen);
 [exists(syntax_bound K),(syntax_table K);split;assumption|exists(syntax_bound K),(syntax_table K);split;[exact mr|exact(and_left _ _ _ cod)]|exact(and_right _ _ _ cod)|].
 apply and_intro;[exact fun_ty|apply and_intro;[exact arg_ty|exact form]].
Qed.
Theorem neutral_variables G Q F T A budget v r p q root s D C S T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg
 (b:H.basis G Q F T A budget v r p q root s D C)(sm:derives G(cfg Q S T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(fr q))(bounds:derives G(observer q v))
 (src:derives G(parts Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(sub Q(s 2)(s 3)f fl))(rawa:derives G(sub Q(s 2)(s 3)a ar))
 (seen:derives G(neutral Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))
 (sorts:applications G(dst F T A)s D v U B c d):derives G(ty(dst F T A)(s 0)D(s 8)(s 11)).
Proof.
 pose(scoped:=origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ b n u).
 eapply(H.head G Q F T A budget v r p q root s D C S T1 A1 f name U B fl(unary CVar(w 0))(w 3)_ b sm n u
 (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src)))(and_intro _ _ _ rawf(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ seen))))var_f).
 intros J g K ur dr br da db na nb m mk size fun_ty shift dom cod;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply(actual J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g budget)(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)
 (rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)(rn g fl)(rn g ar)(ren g w)(rn g arg)K ur dr br da db na nb (H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b));
 [take m fund ArithmeticFusedSymbolicLambdaReturn.price_ren|take m fq ArithmeticParallelPassObservation.frame_rename|take m bounds observer_ren|exact(m _ (fst scoped))|
 exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m(snd scoped))|take m src ArithmeticFusedPathDeclarationApplicationSource.fields_ren|
 take m rawa fact_rename|take m seen ArithmeticFusedPathDeclarationNeutral.obs_ren|pose proof(m _ var_a)as sh;cbn [rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh;exact sh|
 exact mk|exact size|exact fun_ty|exact shift|exact dom|exact cod|exact(sorts J g K ur dr br da db na nb m mk size shift dom cod)].
Qed.
End ArithmeticFusedPathDeclarationNeutralVariables.
Print Assumptions ArithmeticFusedPathDeclarationNeutralVariables.shared.
Print Assumptions ArithmeticFusedPathDeclarationNeutralVariables.neutral_variables.
