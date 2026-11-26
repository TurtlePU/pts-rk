(** Captured source endpoints now require applications at reached lambda
    sites and inside products. Variable typing through an arbitrary
    physical retained-lambda path is discharged here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypedSourceTransfer ArithmeticSourceBinderOffsets ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation
 ArithmeticTypedSourceParallelContractum ArithmeticCapturedLowerEntry ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetFrontier ArithmeticFusedSymbolicOffsetCaptured ArithmeticFusedSymbolicOffsetProducts
 ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicCapturedFrontier ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicCapturedRoot
 ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicRecursivePair ArithmeticTypingRowDescent ArithmeticSourceTypedEndpoint
 ArithmeticFusedPathDeclarationVariable ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationFrontier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation live:=ArithmeticFusedSymbolicCapturedFrontier.live.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation ext:=(binary GExtend). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation root:=ArithmeticFusedSymbolicCapturedRoot.slots. Local Abbreviation prepared:=ArithmeticFusedSymbolicOffsetRoot.prepared.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation limits:=ArithmeticSourceBinderOffsets.limits.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation pair:=ArithmeticFusedSymbolicRecursivePair.pair.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Record applications G Q F T A (r p q v:nat->term):=Applications {
 application:forall J f s D C a b,mv G J f->derives J(live (rename_parameters f Q)(rename_parameters f(dst F T A))(ren f p)(ren f q)(rn f(vertex v(r 1)))s D C)->
 derives J(site (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(s 0)(s 2)(s 1)D(s 3))->derives J(Eq(s 4)(app a b))->
 derives J(ty (rename_parameters f(dst F T A))(s 0)D(s 8)(s 11));
 products:forall J f s D C a b,mv G J f->derives J(live (rename_parameters f Q)(rename_parameters f(dst F T A))(ren f p)(ren f q)(rn f(vertex v(r 1)))s D C)->
 derives J(Eq(s 4)(pi a b))->ArithmeticFusedSymbolicOffsetProducts.applications J (rename_parameters f Q)(rename_parameters f(dst F T A))(ren f p)s D a b }.

Definition methods G Q F T A budget r p q v (ready:derives G(cfg Q F T A budget r))(incl:derives G(inc Q(dst F T A)))(pay:derives G(price Q(dst F T A)))
 (fr:derives G(frame p))(base:derives G(site Q F r(v 0)(v 2)(v 1)(r 1)(v 3)))(zero_cut:derives G(Eq(v 2)Zero))
 (ctx:derives G(Eq(v 1)(ext(r 1)(r 3))))(apps:applications G Q F T A r p q v):
 ArithmeticFusedSymbolicOffsetFrontier.remaining G Q F T A r p q v(r 1).
Proof. destruct apps as [ap prod];constructor;[|exact ap|exact prod].
 intros J f s D C a go physical _ leaf.
 pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(go _ incl)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof(go _ pay)as pp;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in pp.
 pose proof(go _ fr)as ff;rewrite ArithmeticParallelPassObservation.frame_rename in ff.
 pose proof(go _ base)as bb;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in bb.
 pose proof(go _ ctx)as ce;cbn [rename_formula] in ce;rewrite ArithmeticBinaryConstructors.binary_rename in ce.
 rewrite ArithmeticFusedSymbolicSiteGraph.vertex_ren in physical.
 exact (ArithmeticFusedPathDeclarationVariable.variable J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f v)s D C a
 rr ii pp ff bb (go _ zero_cut)ce physical leaf).
Qed.
Definition stage G Q F T A p q (r:nat->term)t x h y j rounds:=forall J f L K,mv G J f->
 derives J(src(rename_parameters f Q)(low(rename_parameters f Q))(Succ(rn f(r 0)))(ext(rn f(r 1))(rn f(r 3)))(rn f t)(rn f(r 4)))->
 derives J(pair(rename_parameters f Q)(ren f p)(ren f q)(rn f(r 0))Zero(rn f(r 2))(rn f t)(rn f(r 4))(rn f x)(rn f h)(rn f(r 5))
  (rn f y)(rn f j)(rn f(r 6))(rn f rounds)L K)->
 applications J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(ren f r)(ren f p)(ren f q)
  (root (rename_parameters f Q)(ren f r)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)L K).
Theorem captured G Q Z budget r p q t x h y j rounds L K (room:derives G(limits Q Z budget))(call:derives G(row Q r t x h y j))
 (lp:derives G(frame p))(rp:derives G(frame q))(first:derives G(next p(r 0)t(r 2)L rounds(r 5)))
 (second:derives G(next q(r 0)(r 4)(r 2)K rounds(r 6)))
 (apps:forall J f F T A,mv G J f->prepared J (rename_parameters f Q)(rename_parameters f Z)(rn f budget)(ren f r)F T A->
 stage J (rename_parameters f Q)F T A(ren f p)(ren f q)(ren f r)(rn f t)(rn f x)(rn f h)(rn f y)(rn f j)(rn f rounds)):
 derives G(typed Z(r 0)(r 1)(r 5)(r 6)(r 9)).
Proof.
 eapply (ArithmeticFusedSymbolicOffsetCaptured.captured G Q Z budget r p q t x h y j rounds L K room call lp rp first second).
 intros J f F T A go made.
 pose proof(go _ room)as rm;rewrite ArithmeticSourceBinderOffsets.limits_ren in rm.
 pose proof(go _ call)as rc;rewrite ArithmeticCapturedLowerEntry.row_ren in rc.
 pose proof(go _ lp)as ff;rewrite ArithmeticParallelPassObservation.frame_rename in ff.
 destruct (ArithmeticFusedSymbolicOffsetCaptured.initial _ _ _ _ _ _ _ _ _ _ _ _ _ rm rc made)as [rr bb].
 pose(ii:=and_left _ _ _ (snd(fst(snd made)))). pose(pp:=and_right _ _ _ (snd(fst(snd made)))).
 intros M g S U move origin obs.
 eapply (methods M (rename_parameters g(rename_parameters f Q))(O.rename_parameters g F)(rn g T)(rn g A)(rn g(rn f budget))(ren g(ren f r))
 (ren g(ren f p))(ren g(ren f q))
 (root (rename_parameters g(rename_parameters f Q))(ren g(ren f r))(rn g(rn f t))(rn g(rn f x))(rn g(rn f h))(rn g(rn f y))(rn g(rn f j))(rn g(rn f rounds))S U)).
 - rewrite <-ArithmeticFusedSymbolicOffsetSite.config_ren;apply move;exact rr.
 - pose proof(move _ ii)as i0;rewrite ArithmeticTypedSourceTransfer.includes_rename in i0;exact i0.
 - pose proof(move _ pp)as p0;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in p0;exact p0.
 - rewrite <-ArithmeticParallelPassObservation.frame_rename;apply move;exact ff.
 - pose proof(move _ bb)as b0;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren,ArithmeticBinaryConstructors.binary_rename in b0;exact b0.
 - apply eq_reflexivity.
 - apply eq_reflexivity.
 - exact (apps J f F T A go made M g S U move origin obs).
Qed.
End ArithmeticFusedPathDeclarationFrontier.
Print Assumptions ArithmeticFusedPathDeclarationFrontier.captured.
