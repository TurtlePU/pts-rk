(** Lookup in a literal original context extension. Only a predecessor lookup
    is sent to the induction hypothesis; both weakenings use the original
    declaration child and retain the output named by the source Lookup. *)
From Stdlib Require Import List.
From ManuscriptLookupPhysical Require Physical Cases.
From ManuscriptLookupExtension Require Receiver Step.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptFormationGraph Require RuleGraph CutWalk.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticCallArguments ArithmeticArgumentPruning ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition incoming G W R q (a:env) c := forall J f,mv G J f->forall j X,
 derives J(row(rn f W)(rn f R)Lookup[rn f(a 1);j;X])->
 derives J(Reserve.typed(rn f q)(rn f(a 0))(rn f(a 1))X(rn f c)).
Lemma incoming_move G J f W R q a c (m:mv G J f)(ih:incoming G W R q a c):
 incoming J(rn f W)(rn f R)(rn f q)(act f a)(rn f c).
Proof.
 intros K u v j X lk;unfold act in *;repeat rewrite ArithmeticEquality.rename_term_comp in lk;repeat rewrite ArithmeticEquality.rename_term_comp.
 refine(ih K(fun i=>u(f i)) _ j X lk).
 Unshelve. intros F proof;pose proof(v _ (m _ proof))as both;rewrite ArithmeticDomainSyntax.rename_formula_comp in both;exact both.
Qed.
Lemma decl_ren a f:rn f(Physical.declaration a)=Physical.declaration(act f a).
Proof. unfold Physical.declaration;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.

Theorem at_receiver G W R q P H a c i Y z
 (src:derives G(raw W R))(dst:derives G(raw q P))(dim:derives G(Depth.model(Workspace.price q)H))
 (grow:le G W q)(fee:le G(it Schedule.levels q)z)(site:Physical.frame G q P(Workspace.price q)H a c)
 (hit:derives G(row W R Lookup[ext(a 1)(a 4);i;Y]))(ih:incoming G W R q a c):
 derives G(Step.result z a Y c).
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W q R P op xs grow src dst).
 pose(ext_hit:=copy _ _ hit).
 eapply(Cases.split G W R(a 1)(a 4)i Y _ src hit).
 all:intros J f m;rewrite Step.moved;
  pose proof(m _ dst)as sr;rewrite model_rename in sr;
  pose proof(m _ dim)as ht;rewrite Depth.model_ren in ht;unfold Workspace.price in ht;rewrite ArithmeticTermTowerBounds.iterate_rename in ht;
  pose proof(m _ fee)as size;cbn [rename_formula]in size;rewrite ArithmeticTermTowerBounds.iterate_rename in size;
  pose(fr:=Step.move_frame _ _ _ _ _ _ _ _ m site);
  pose proof(m _ ext_hit)as lk;rewrite fact_rename in lk;cbn [map rename_term]in lk;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 - intros eq shift;refine(Step.newest _ _ _ _ _ _ _ _ sr ht fr _ size).
   Unshelve. eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact eq|apply eq_reflexivity|exact lk].
 - intros j X eq tail shift.
   pose(prior:=ih J f m j X tail).
   pose proof(m _ src)as old;rewrite model_rename in old.
   pose(prev:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (m _ grow) old sr tail).
   eapply(Step.older _ _ _ _ _ _ j X _ _ sr ht fr prev _ size prior).
   Unshelve. eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact eq|apply eq_reflexivity|exact lk].
Qed.

Theorem from_child G W R q a c i Y z (src:derives G(raw W R))
 (grow:le G W q)(fee:le G(it Schedule.levels q)z)
 (guard:derives G(RuleGraph.guard W R RuleGraph.extend a))
 (child:derives G(row W R Tree[c;Physical.declaration a]))
 (hit:derives G(row W R Lookup[ext(a 1)(a 4);i;Y]))(ih:incoming G W R q a c):
 derives G(Step.result z a Y c).
Proof.
 eapply(Receiver.tables G q);intros J f m P H dst dim;rewrite Step.moved.
 pose proof(m _ src)as old;rewrite model_rename in old.
 pose proof(m _ child)as tr;pose proof(m _ hit)as lk;rewrite fact_rename in tr,lk;cbn[map rename_term]in tr,lk;
 rewrite decl_ren in tr;rewrite ArithmeticBinaryConstructors.binary_rename in lk.
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ fee)as size;cbn[rename_formula]in size;rewrite ArithmeticTermTowerBounds.iterate_rename in size.
 refine(at_receiver J _ _ _ P H(act f a)(rn f c)(rn f i)(rn f Y)(rn f z)old dst dim(m _ grow)size _ lk
  (incoming_move _ _ _ _ _ _ _ _ m ih)).
 exact(Physical.at_receiver _ _ _ _ _ _ _ (act f a) _ old dst dim(m _ grow)(Schedule.declaration_room _ _ _ (m _ grow))gd tr).
Qed.
Print Assumptions from_child.
