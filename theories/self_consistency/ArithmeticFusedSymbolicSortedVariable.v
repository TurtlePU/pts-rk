(** At a variable below an arbitrary product subtree the finite path
    supplies both the lookup map and the typed operand. Thus only
    application sites remain in that subtree. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticTypedSourceTransfer
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetProductPath
 ArithmeticFusedSymbolicMappedVariable ArithmeticFusedSymbolicVariablePoints ArithmeticFusedSymbolicSortedReach ArithmeticFusedSymbolicSortedSite
 ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedTerminals ArithmeticFusedSymbolicLambdaReturn ArithmeticArgumentPruning ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicSortedVariable.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation at0:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation st:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result. Local Abbreviation path:=ArithmeticFusedSymbolicSortedGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSortedGraph.vertex. Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition at_site G Q F T A budget r p s name (ready:derives G(cfg Q F T A budget r))(incl:derives G(inc Q(target F T A)))(pay:derives G(price Q(target F T A)))
 (ss:derives G(st Q(target F T A)p s))(origin:derives G(at0 Q F r (s 1)(s 3)(s 2)(s 12)(s 4)))(lit:derives G(Eq(s 5)(var name))):
 derives G(result(target F T A)s).
Proof.
 pose (wf:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ss)))).
 pose (chosen:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ origin))wf).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact chosen|];intros J f V m pt;rewrite ArithmeticFusedSymbolicSortedSite.result_ren.
 pose proof (m _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof (m _ ss) as child;rewrite ArithmeticFusedSymbolicSortedSite.state_ren in child. pose proof (m _ origin) as ok;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in ok.
 pose proof (m _ lit) as shape;cbn [rename_formula] in shape;rewrite ArithmeticArgumentPruning.unary_rename in shape.
 pose (P:=rename_parameters f Q);pose (Z:=rename_parameters f(target F T A));pose (v:=ren f s);pose (w:=ren f p).
 eapply (ArithmeticFusedSymbolicVariablePoints.sorted J P Z w v v (rn f(r 0))(rn f name));
 [field rr|field rr|pose proof(m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii;exact ii|pose proof(m _ pay) as bp;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in bp;exact bp|
 exact child|field ok|exact (ArithmeticFusedSymbolicSortedReach.root _ _ _ _ _ child)|exact child|exact shape|].
 eapply (ArithmeticFusedSymbolicMappedVariable.obligations J P Z (v 1)(v 2)(v 3)(v 4)(rn f name)(v 6)(v 7)(v 8)(v 9)(v 12)V);[field rr|field pt|field pt].
Qed.
Definition application G Q Z p root:=forall J f s a b,mv G J f->derives J(st (rename_parameters f Q)(rename_parameters f Z)(ren f p)s)->
 derives J(path (rename_parameters f Q)(rename_parameters f Z)(ren f p)(rn f root)s)->derives J(Eq(s 5)(app a b))->derives J(result (rename_parameters f Z)s).
Definition cases G Q F T A budget r p root (ready:derives G(cfg Q F T A budget r))(incl:derives G(inc Q(target F T A)))(pay:derives G(price Q(target F T A)))(fr:derives G(frame p))
 (st0:derives G(st Q(target F T A)p root))(base:derives G(at0 Q F r (root 1)(root 3)(root 2)(root 12)(root 4)))(ap:application G Q(target F T A)p(vertex root)):
 ArithmeticFusedSymbolicSortedTerminals.cases G Q(target F T A)p(vertex root).
Proof.
 constructor;[|exact ap]. intros J f s a m ss hit shape. pose proof(m _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(m _ st0) as sr;rewrite ArithmeticFusedSymbolicSortedSite.state_ren in sr. pose proof(m _ base) as start;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in start.
 rewrite ArithmeticFusedSymbolicSortedGraph.vertex_ren in hit. pose proof(m _ fr) as pp;rewrite ArithmeticParallelPassObservation.frame_rename in pp.
 pose (now:=ArithmeticFusedSymbolicOffsetProductPath.travel J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)
 (rename_parameters f(target F T A))(ren f p)(ren f root)s rr pp sr start hit).
 eapply (at_site J (rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)s a);
 [exact rr|pose proof (m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii;exact ii|pose proof(m _ pay) as bp;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in bp;exact bp|
 exact ss|exact now|exact shape].
Qed.
End ArithmeticFusedSymbolicSortedVariable.
Print Assumptions ArithmeticFusedSymbolicSortedVariable.cases.
