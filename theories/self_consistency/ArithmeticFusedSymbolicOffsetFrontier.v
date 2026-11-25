(** The remaining methods after the original telescope has been carried
    through retained lambdas and nested products. The variable and
    application methods at a lambda endpoint receive its actual offset
    certificate. The product method supplies applications alone. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicCapturedFrontier ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicOffsetProducts ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicLambdaReturn ArithmeticTypedSourceTransfer.
Module ArithmeticFusedSymbolicOffsetFrontier.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation at0:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation live:=ArithmeticFusedSymbolicCapturedFrontier.live. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation applications:=ArithmeticFusedSymbolicOffsetProducts.applications.
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Record remaining G Q F T A r p q root D0:=Methods {
 variable:forall J f s D C a,mv G J f->derives J(live (rename_parameters f Q)(rename_parameters f(target F T A))(ren f p)(ren f q)(rn f(vertex root D0))s D C)->
 derives J(at0 (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(s 0)(s 2)(s 1)D(s 3))->derives J(Eq(s 4)(var a))->derives J(ty (rename_parameters f(target F T A))(s 0) D(s 8)(s 11));
 application:forall J f s D C a b,mv G J f->derives J(live (rename_parameters f Q)(rename_parameters f(target F T A))(ren f p)(ren f q)(rn f(vertex root D0))s D C)->
 derives J(at0 (rename_parameters f Q)(O.rename_parameters f F)(ren f r)(s 0)(s 2)(s 1)D(s 3))->derives J(Eq(s 4)(app a b))->derives J(ty (rename_parameters f(target F T A))(s 0) D(s 8)(s 11));
 products:forall J f s D C a b,mv G J f->derives J(live (rename_parameters f Q)(rename_parameters f(target F T A))(ren f p)(ren f q)(rn f(vertex root D0))s D C)->
 derives J(Eq(s 4)(pi a b))->applications J (rename_parameters f Q)(rename_parameters f(target F T A))(ren f p)s D a b }.
Definition construct G Q F T A (budget:term) r p q root D0 (ready:derives G(cfg Q F T A budget r))(incl:derives G(inc Q(target F T A)))
 (pay:derives G(price Q(target F T A)))(fr:derives G(frame p))(start:derives G(at0 Q F r(root 0)(root 2)(root 1)D0(root 3)))
 (methods:remaining G Q F T A r p q root D0):ArithmeticFusedSymbolicCapturedFrontier.methods G Q(target F T A)p q(vertex root D0).
Proof.
 destruct methods as [vr ap prod];constructor.
 all: first [intros J f s D C a b m physical eq0|intros J f s D C a m physical eq0];
 pose proof(m _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr;
 pose proof(m _ fr) as pp;rewrite ArithmeticParallelPassObservation.frame_rename in pp;
 pose proof(m _ start) as old;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in old;
 pose proof(and_left _ _ _ (and_right _ _ _ physical)) as path;rewrite ArithmeticFusedSymbolicSiteGraph.vertex_ren in path;
 pose (now:=ArithmeticFusedSymbolicOffsetLambdaPath.travel J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)(rn f D0)s D rr pp old path).
 - exact (vr J f s D C a m physical now eq0).
 - exact (ap J f s D C a b m physical now eq0).
 - eapply (ArithmeticFusedSymbolicOffsetProducts.cases J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)s D a b);
   [exact rr|pose proof(m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii;exact ii|pose proof(m _ pay) as bp;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in bp;exact bp|
    exact pp|exact now|exact (prod J f s D C a b m physical eq0)].
Qed.
End ArithmeticFusedSymbolicOffsetFrontier.
Print Assumptions ArithmeticFusedSymbolicOffsetFrontier.construct.
