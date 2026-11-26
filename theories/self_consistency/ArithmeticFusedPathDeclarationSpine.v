(** A neutral operator which becomes a lambda or takes a head step
    inherits the captured declaration's grade, at the original lexical
    cutoff of a reached site. Its domain and codomain grades are read
    from the particular application occurrence. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticSelectedVariableClassifier ArithmeticTypingOffsetParameters
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedSymbolicRecursiveTyping
 ArithmeticNeutralSpineOrigin ArithmeticNeutralSpineLeaves ArithmeticNeutralSpineInduction ArithmeticNeutralSpineGrade ArithmeticTypedProductGrades
 ArithmeticNormalizedApplicationOrigin ArithmeticTypedSourcePackets ArithmeticJointBetaInputs ArithmeticCapturedInnerReadCases ArithmeticCapturedSpineGrades
 ArithmeticSourceBetaApplicationParts ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticParallelPassObservation
 ArithmeticBinaryConstructors ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationSpine.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend). Local Abbreviation lam:=(binary TLam).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation basis:=ArithmeticNeutralSpineLeaves.basis. Local Abbreviation spine:=ArithmeticNeutralSpineInduction.input.
Local Abbreviation fields:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation weak Q n t h x:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))ArithmeticNormalizedProgram.WeakTarget[n;t;h;x]).
Local Abbreviation sub Q k u f x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;f;x]).
Local Abbreviation grade:=ArithmeticNeutralSpineGrade.priced. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation cash:=ArithmeticFusedSymbolicRecursiveTyping.source. Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation non t:=(Not(ArithmeticTypedEnvironmentSyntax.lambda t)). Local Abbreviation ret:=ArithmeticCapturedInnerReadCases.result.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition slots n C k u r (i:nat):=nth i[Succ n;C;k;u;r;n]Zero.
Definition selected G Q F T A budget r p q root D0 s D (ready:derives G(cfg Q F T A budget r))(root_depth:derives G(dep(r 0)(root 2)(root 0)))
 (zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(root_size:derives G(Le(root 1)(normal_bound Q)))
 (hit:derives G(path Q p q(vertex root D0)s D))(size:derives G(Le(s 1)(normal_bound Q))):
 basis G Q(dst F T A)(slots(s 0)(s 1)(s 2)(s 3)(r 8)).
Proof.
 intros J f name V go num0 typing.
 pose proof(go _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(go _ root_ctx)as cc;cbn [rename_formula] in cc;rewrite ArithmeticBinaryConstructors.binary_rename in cc.
 pose proof(go _ hit)as hh;rewrite ArithmeticFusedSymbolicSiteGraph.path_ren,ArithmeticFusedSymbolicSiteGraph.vertex_ren in hh.
 pose(P:=rename_parameters f Q). pose(v:=ren f s).
 pose(lk:=ArithmeticSelectedVariableClassifier.at_index J P(Succ(v 0))(v 1)name(v 2)V(and_left _ _ _ rr)num0 typing).
 exact (ArithmeticFusedPathDeclarationSourceGrade.at_path J P(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)(rn f D0)v(rn f D)V
 rr(go _ root_depth)(go _ zero_cut)cc(go _ root_size)hh(go _ size)(and_right _ _ _ lk)).
Qed.
Definition original G Q j n D f a T A B c cv d dv x h p (info:derives G(fields Q j n D f a T A B c cv d dv x h p)):
 derives G(parts Q n D f a T A B c cv d dv x h p).
Proof.
 pose(fn:=and_left _ _ _ info). pose(au:=and_left _ _ _ (and_right _ _ _ info)).
 pose(a0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ info))). pose(b0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ info)))).
 pose(t0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ info))))).
 pose(rows:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ info))))).
 unfold parts,ArithmeticNormalizedApplicationOrigin.parts.
 repeat first [exact (and_left _ _ _ (and_left _ _ _ fn))|exact (and_left _ _ _ (and_left _ _ _ au))|exact (and_left _ _ _ a0)|exact (and_left _ _ _ b0)|
 exact (and_left _ _ _ (and_left _ _ _ t0))|exact (and_right _ _ _ (and_left _ _ _ t0))|exact rows|field rows|apply and_intro].
Qed.
Definition triggered G Q Z j n C k u r f a T A B c cv d dv x h p fr w y
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(i:derives G(inc Q Z))(base:basis G Q Z(slots n C k u r))
 (data:derives G(fields Q j(Succ n)C f a T A B c cv d dv x h p))(nl:derives G(non f))(rr:derives G(sub Q k u f fr))
 (event:derives G(Or(Eq fr(lam w y))(weak Q n fr w y))):
 derives G(And(bounds cv dv r)(grade Z r(Succ n)C T)).
Proof.
 pose(v:=slots n C k u r). pose(fn:=and_left _ _ _ data).
 assert(inp:derives G(spine Q v f(pi A B)fr w y)) by (apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ fn))|apply and_intro;[exact (and_right _ _ _ (and_left _ _ _ fn))|
  apply and_intro;[exact nl|apply and_intro;assumption]]]).
 pose(pr:=ArithmeticNeutralSpineInduction.run G Q Z v (ArithmeticNeutralSpineOrigin.induction G Q Z v mq mz i base)f(pi A B)fr w y inp).
 exact (ArithmeticNeutralSpineGrade.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mz i (original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ data) pr).
Qed.
Definition credit kind Q r n C T cv dv:=match kind with ArithmeticCapturedInnerReadCases.Neutral=>Eq Zero Zero|_=>And(bounds cv dv r)(grade Q r(Succ n)C T)end.
Theorem at_read G Q Z j n C k u r t f a T A B c cv d dv x h p fr ar script z kind v
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(i:derives G(inc Q Z))(base:basis G Q Z(slots n C k u r))
 (src:derives G(cash Q(Succ j)(Succ n)C t T))(shape:derives G(Eq t(app f a)))
 (data:derives G(fields Q j(Succ n)C f a T A B c cv d dv x h p))(rr:derives G(sub Q k u f fr))
 (read0:derives G(ret kind Q n fr ar script z v)):derives G(credit kind Z r n C T cv dv).
Proof.
 assert(nf:derives G(norm Q(Succ n)(app f a)))by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_left _ _ _ src))];eqs).
 pose(nl:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mq nf).
 destruct kind;[apply eq_reflexivity| |];eapply (triggered G Q Z j n C k u r f a T A B c cv d dv x h p fr(v 2)(v 3));
 [exact mq|exact mz|exact i|exact base|exact data|exact nl|exact rr|apply or_left;field read0|
  exact mq|exact mz|exact i|exact base|exact data|exact nl|exact rr|apply or_right;field read0].
Qed.
End ArithmeticFusedPathDeclarationSpine.
Print Assumptions ArithmeticFusedPathDeclarationSpine.at_read.
